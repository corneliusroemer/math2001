// Open every built page over file:// with all non-file requests blocked; report blocked
// requests, page errors, and MathJax output so offline rendering is verified.
const { chromium } = require('playwright');
const fs = require('fs'), path = require('path');
(async () => {
  const dir = path.resolve(process.argv[2]);
  const browser = await chromium.launch();
  let bad = 0;
  for (const f of fs.readdirSync(dir).filter(f => f.endsWith('.html')).sort()) {
    const page = await browser.newPage();
    const blocked = [], errors = [];
    await page.route('**/*', r => r.request().url().startsWith('file:') ? r.continue() : (blocked.push(r.request().url()), r.abort()));
    page.on('pageerror', e => errors.push(e.message));
    // search.html first tries an XHR for searchindex.js, which file:// forbids, then falls back to a script tag
    page.on('requestfailed', r => { if (r.url().startsWith('file:') && r.resourceType() !== 'xhr') errors.push('missing ' + r.url()); });
    await page.goto('file://' + path.join(dir, f));
    const nMath = await page.evaluate(() => document.querySelectorAll('.math').length);
    if (nMath) await page.waitForFunction(() => window.MathJax && MathJax.startup && MathJax.startup.promise, null, { timeout: 20000 })
      .then(() => page.evaluate(() => MathJax.startup.promise));
    const rendered = await page.evaluate(() => document.querySelectorAll('mjx-container').length);
    const mjErr = await page.evaluate(() => document.querySelectorAll('mjx-merror').length);
    const ok = !blocked.length && !errors.length && rendered >= nMath && !mjErr;
    if (!ok) bad++;
    console.log(`${ok ? 'OK ' : 'BAD'} ${f}: math ${nMath} rendered ${rendered} mjx-errors ${mjErr} blocked ${blocked.length} errors ${errors.length}`,
      blocked.slice(0, 3).join(' '), errors.slice(0, 3).join(' | '));
    await page.close();
  }
  await browser.close();
  process.exit(bad ? 1 : 0);
})();
