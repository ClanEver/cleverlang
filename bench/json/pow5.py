#!/usr/bin/env python3
"""Prints the POW5 table of json.clvr: 5^q for q = -342 .. 308 as 128-bit words, the top bit
set, truncated for q >= 0 and rounded up from 2^b / 5^-q for q < 0 (the table of fast_float's
Eisel-Lemire implementation, recomputed here). check.py tests the result, not this script."""
vals=[]
for q in range(-342,0):
    p5=5**-q; z=0
    while (1<<z)<p5: z+=1
    if q>=-27:
        c=2**(z+127)//p5+1
    else:
        c=2**(2*z+128)//p5+1
        while c>=(1<<128): c//=2
    vals.append(c)
for q in range(0,309):
    p5=5**q
    while p5<(1<<127): p5*=2
    while p5>=(1<<128): p5//=2
    vals.append(p5)
assert all((1<<127)<=v<(1<<128) for v in vals), "normalized"
words=[]
for v in vals: words += [v>>64, v&((1<<64)-1)]
lines=[]
for i in range(0,len(words),4):
    lines.append("  "+", ".join("0x%016x"%w for w in words[i:i+4]))
print("private const POW5: Array<U64, %d> = [\n%s\n]" % (len(words), ",\n".join(lines)))
