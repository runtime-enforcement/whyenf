#!/usr/bin/env python3
"""normdot.py FILE...: print the files with the `subgraph cluster_N` blocks of the SCCs in the
order of N (OCaml lists them in the order of a hash table)."""
import re, sys
for f in sys.argv[1:]:
    lines = open(f).read().split('\n')
    out, i = [], 0
    while i < len(lines):
        if re.match(r'  subgraph cluster_\d+ \{$', lines[i]):
            blocks = []
            while i < len(lines) and re.match(r'  subgraph cluster_\d+ \{$', lines[i]):
                j = lines.index('  }', i)
                blocks.append(lines[i:j + 1]); i = j + 1
            blocks.sort(key=lambda b: int(re.search(r'\d+', b[0]).group()))
            for b in blocks: out += b
        else:
            out.append(lines[i]); i += 1
    print('\n'.join(out))
