/* =====================================================================
   julius-libro.js — arranca los widgets de JuLIus en las páginas de ESTE libro (script propio del libro)

   Los widgets (md/libro/julius/, copiados de JuLIus con `julia JuLIus/embed/build.jl md/libro/julius`) se preparan en
   markdeepOptions.onLoad, que llamaba el markdeep modificado de la web de la asignatura. En este libro las páginas
   usan markdeep 2, que solo llama a UN postRenderCallback: el despachador común window.libroTrasDibujar del sistema.
   Este script, que se carga DESPUÉS de julius-embed.js (libro.toml, [web] scripts), apunta en ese despachador la
   función que julius-embed.js dejó en markdeepOptions.onLoad. No toca nada de JuLIus.
   (Y deja una sola clase «julius» por bloque: ver unaVezPorBloque.)
   ===================================================================== */
(function () {
    'use strict';

    var arrancar = window.markdeepOptions && window.markdeepOptions.onLoad;
    if (typeof arrancar !== 'function') { return; }        // (sin julius-embed.js no hay nada que hacer)

    var hecho = false;
    trasDibujar(function () { if (!hecho) { hecho = true; unaVezPorBloque(); arrancar(); enlacesALaAplicacion(); } });

    // Los enlaces a la APLICACIÓN de JuLIus: la aplicación está en el ordenador del lector y solo mientras está en marcha,
    // en el primer puerto libre entre el 8000 y el 8009 (JuLIus/web/start.jl): julius-embed.js la busca y deja la
    // promesa window.JULIUS_FOUND (su dirección, o null). Con ella:
    //  - los enlaces con data-julius-app (las tarjetas de la portada y de la página de Prácticas) van de entrada a donde
    //    dice su href (cómo arrancarla); si JuLIus está en marcha, pasan a la aplicación (data-julius-app, una ruta suya:
    //    "/", "/notebook?practice=P3"…) y su descripción, a la de data-julius-desc;
    //  - los enlaces escritos en el texto a http://127.0.0.1:8000/… (las notas «Ejercicios» de los capítulos) pasan al
    //    puerto en que esté, si no es el 8000.
    function enlacesALaAplicacion() {
        if (!window.fetch) { return; }
        var hallado = window.JULIUS_FOUND || comprobar(window.JULIUS_API || 'http://127.0.0.1:8000');
        hallado.then(function (base) {
            if (!base) { return; }                          // (sin JuLIus: los enlaces se quedan como están)
            base = base.replace(/\/$/, '');
            document.querySelectorAll('a[data-julius-app]').forEach(function (a) {
                a.href = base + a.getAttribute('data-julius-app');
                a.target = '_blank';
                var desc = a.querySelector('.desc');
                if (desc && a.getAttribute('data-julius-desc')) { desc.textContent = a.getAttribute('data-julius-desc'); }
                a.classList.add('julius-en-marcha');
            });
            document.querySelectorAll('a[href^="http://127.0.0.1:8000/"]').forEach(function (a) {
                a.href = base + a.getAttribute('href').slice('http://127.0.0.1:8000'.length);
            });
        });
    }

    // (con una copia de los widgets anterior a JULIUS_FOUND: ¿responde JuLIus en esa dirección?)
    function comprobar(base) {
        return fetch(base + '/api/health', {cache: 'no-store'})
            .then(function (r) { return r.ok ? base : null; })
            .catch(function () { return null; });
    }

    // markdeep 2 pone la clase del bloque («~~~~ none julius») en DOS elementos: un div que envuelve el <pre> y el div
    // interior del código. julius-embed.js tomaría cada bloque dos veces (sin servidor, dos avisos): se deja solo el
    // envolvente, que es el que el widget sustituye entero.
    function unaVezPorBloque() {
        document.querySelectorAll('.julius .julius').forEach(function (d) { d.classList.remove('julius'); });
    }

    function trasDibujar(fn) {            // el mismo despachador que md/ejecutable.js, md/plegables.js...
        if (!window.libroTrasDibujar) {
            window.libroTrasDibujar = [];
            var despachar = function () {
                window.libroTrasDibujar.forEach(function (f) { try { f(); } catch (e) { console.error(e); } });
            };
            window.markdeepOptions = window.markdeepOptions || [];
            if (Array.isArray(window.markdeepOptions)) {
                window.markdeepOptions.push({postRenderCallback: despachar});
            } else {
                var anterior = window.markdeepOptions.postRenderCallback;
                window.markdeepOptions.postRenderCallback = function () { if (anterior) { anterior(); } despachar(); };
            }
        }
        window.libroTrasDibujar.push(fn);
    }
})();
