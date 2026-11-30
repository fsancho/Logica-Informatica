/* =====================================================================
   julius-libro.js — arranca los widgets de JuLIus en las páginas de ESTE libro (script propio del libro)

   Los widgets (md/julius/, copiados de JuLIus con `julia JuLIus/embed/build.jl md/julius`) se preparan en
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

    // Los enlaces a la APLICACIÓN de JuLIus (la tarjeta «JuLIus» de los Recursos de la portada): la aplicación está en el
    // ordenador del lector (JULIUS_API, 127.0.0.1:8000) y solo mientras está en marcha. El enlace va de entrada a donde
    // dice su href (cómo arrancarla); si JuLIus responde, pasa a la aplicación (data-julius-app, una ruta suya: "/",
    // "/notebook"…) y su descripción, a la de data-julius-desc.
    function enlacesALaAplicacion() {
        var enlaces = document.querySelectorAll('a[data-julius-app]');
        if (!enlaces.length || !window.fetch) { return; }
        var base = (window.JULIUS_API || 'http://127.0.0.1:8000').replace(/\/$/, '');
        fetch(base + '/api/health', {cache: 'no-store'}).then(function (r) {
            if (!r.ok) { return; }
            enlaces.forEach(function (a) {
                a.href = base + a.getAttribute('data-julius-app');
                a.target = '_blank';
                var desc = a.querySelector('.desc');
                if (desc && a.getAttribute('data-julius-desc')) { desc.textContent = a.getAttribute('data-julius-desc'); }
                a.classList.add('julius-en-marcha');
            });
        }).catch(function () { /* (sin JuLIus: el enlace se queda como está) */ });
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
