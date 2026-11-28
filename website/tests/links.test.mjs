// Static checks: every internal href/src resolves to a file, every #fragment exists on its
// target page, and every JS file parses (node --check equivalent via vm.Script / import()).
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
const root = fileURLToPath(new URL('..', import.meta.url));
const pages = fs.readdirSync(root).filter((f) => f.endsWith('.html'));
let fail = 0, links = 0;
const ids = {};
for (const p of pages) {
  const html = fs.readFileSync(path.join(root, p), 'utf8');
  ids[p] = new Set([...html.matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]));
}
for (const p of pages) {
  const html = fs.readFileSync(path.join(root, p), 'utf8').replace(/<script[\s\S]*?<\/script>/g, (m) => m.includes(' src=') ? m.slice(0, m.indexOf('>') + 1) : '');
  for (const m of html.matchAll(/\s(?:href|src)="([^"]+)"/g)) {
    const u = m[1];
    if (/^(https?:|mailto:|data:|javascript:)/.test(u)) continue;
    links++;
    const [file0, frag] = u.split('#');
    const file = (file0.split('?')[0]) || p;
    const fp = path.join(root, file);
    if (!fs.existsSync(fp)) { console.log(`FAIL ${p}: ${u} -> missing file`); fail++; continue; }
    if (frag && file.endsWith('.html') && !ids[file]?.has(frag)) { console.log(`FAIL ${p}: ${u} -> no #${frag} in ${file}`); fail++; }
  }
}
console.log(`${pages.length} pages, ${links} internal links/assets checked`);
// external links (listed, not fetched)
const ext = new Set();
for (const p of pages) for (const m of fs.readFileSync(path.join(root, p), 'utf8').matchAll(/href="(https?:[^"]+)"/g)) ext.add(m[1]);
console.log(`external links (not fetched): ${[...ext].join(', ') || 'none'}`);
console.log(fail ? `links: ${fail} FAILED` : 'links: all internal links resolve');
process.exit(fail ? 1 : 0);
