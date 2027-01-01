// Keep the README summary in sync with the compiled catalog.
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {catalog,read} from './Catalog.mjs';

const write=process.argv[2]==='--write';
assert.ok(process.argv.length===2 || (write && process.argv.length===3),
  'Usage: node scripts/SyncCounts.mjs [--write]');
const {names,theorems}=catalog();
const file='README.md';
const text=read(file);
const block=/^<!-- phillib-counts -->\n.*\n<!-- \/phillib-counts -->$/gm;
assert.equal(text.match(block)?.length,1,'Expected one README counts block');
const summary='**'+names.length+' topic modules · '+theorems.length+' named theorems**';
const next=text.replace(block,'<!-- phillib-counts -->\n'+summary+'\n<!-- /phillib-counts -->');
if(next!==text){
  if(!write)throw Error('Run node scripts/SyncCounts.mjs --write to update README.md');
  writeFileSync(file,next);
}
console.log(summary);
