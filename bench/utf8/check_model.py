#!/usr/bin/env python3
"""Differential check: Clever reference interpreter versus Python strict UTF-8."""
import argparse
import json
from pathlib import Path
import random
import subprocess

p=argparse.ArgumentParser()
p.add_argument("--compiler",type=Path,required=True)
o=p.parse_args()
source=Path(__file__).resolve().parent/"validate.clvr"
rng=random.Random(714920)
cases=[b"",b"hello",b"\x00",b"\xef\xbb\xbf",b"\xf4\x8f\xbf\xbf",
       b"\xc0\x80",b"\xe0\x80\x80",b"\xed\xa0\x80",b"\xf0\x80\x80\x80",
       b"\xf4\x90\x80\x80",b"\xff",b"\x80"]
for offset in [13,14,15,16,61,62,63,64,125,126,127,128]:
    for suffix in ["€😀".encode(),b"\xf0\x9f\x98",b"\xed\xa0\x80"]:
        cases.append(b"a"*offset+suffix)
for n in [0,1,15,16,17,63,64,65,127,128,129,1024]:
    cases.extend([bytes(rng.randrange(128) for _ in range(n)),rng.randbytes(n)])
for data in cases:
    try:data.decode("utf-8"); expected=True
    except UnicodeDecodeError:expected=False
    result=subprocess.check_output([str(o.compiler),"run",str(source),"utf8_validate",
                                    json.dumps(list(data))],text=True).strip()
    assert result==str(expected).lower(),(data,result,expected)
print(f"PASS {len(cases)} interpreter cases against Python strict UTF-8")
