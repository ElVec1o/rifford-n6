# VERBATIM COPY of n6_lean/ctlF/ctl.py (seat N6L-F), shipped for the CI negative controls (seat G, 2026-12-11).
#!/usr/bin/env python3
# seat N6L-F: negative controls for Ck.chkSlice. Thin glue: parses ONE slice of a bundle by the Ck grammar,
# records token positions per category, writes a mutated bundle (only that slice changed).
# usage: ctl.py survey BUNDLE n unit k        -> categories present in slice k
#        ctl.py mut BUNDLE n unit k CAT IDX OUT -> mutate the IDX-th occurrence of CAT, write OUT
import sys
TAB = [4,4,4,4,5,5,5,5,5,5,5,4,4,4,4]+[4]*35
TABLEN = [2,2,2,3,4,4,4,5,4,4,4,2,2,2,3]+[2]*35
def leb(b, p):
    a = 0; s = 0
    while True:
        c = b[p]; a |= (c & 127) << s; p += 1
        if c < 128: return a, p
        s += 7
def enc(x):
    o = bytearray()
    while True:
        c = x & 127; x >>= 7
        if x == 0: o.append(c); return bytes(o)
        o.append(c | 128)
def read_bundle(path):
    b = open(path, 'rb').read(); p = 0
    magic, p = leb(b, p); nv, p = leb(b, p)
    c0 = p; nc, p = leb(b, p)
    for _ in range(nc):
        nr, p = leb(b, p)
        for _ in range(nr * (nv + 1)): _, p = leb(b, p)
    cells = b[c0:p]; ns, p = leb(b, p); sl = []
    for _ in range(ns):
        ln, p = leb(b, p); nt, p = leb(b, p); sl.append((b[p:p+ln], nt)); p += ln
    return nv, cells, sl
def toks(sb):
    t = []; p = 0
    while p < len(sb): x, p = leb(sb, p); t.append(x)
    return t
class P:
    def __init__(s, t, n, unit): s.t = t; s.p = 0; s.n = n; s.unit = unit; s.L = n if unit else 2*n-1; s.cat = {}
    def mark(s, c, pos): s.cat.setdefault(c, []).append(pos)
    def nx(s): v = s.t[s.p]; s.p += 1; return v
    def fact(s):
        s.mark('facttag', s.p); s.nx(); s.nx(); m = s.nx()
        for _ in range(m): s.mark('rowidx', s.p); s.nx(); s.mark('mult', s.p); s.nx()
    def block(s, ne):
        fl = []
        for _ in range(ne):
            if s.t[s.p] > 0: s.mark('dom', s.p)
            fl.append(s.nx())
        for f in fl:
            if f > 0: s.fact()
        return sum(1 for f in fl if f == 0)
    def leaf(s):
        kind = s.nx(); n = s.n
        if kind == 0:
            bid = s.nx(); k = s.nx(); s.nx()
            for _ in range(k): s.nx()
            a = s.block(k+1); b = s.block(k+1)
            for _ in range(n-1-k + a*b): s.fact()
        elif kind in (2, 3):
            s.mark('lid', s.p); lid = s.nx(); f = TAB[lid]; k = n-1-f
            if kind == 3: s.nx()
            tl = tu = 0
            for _ in range(TABLEN[lid]):
                s.nx()
                for _ in range(k): s.nx()
                if kind == 2: tl += s.block(k+1); tu += s.block(k+1)
                else:
                    for _ in range(2*k+2): s.fact()
            for _ in range(tl*tu): s.fact()
        else: raise Exception('kind')
    def tree(s):
        tag = s.nx()
        if tag == 0:
            s.mark('split', s.p - 1)
            for _ in range(s.L): s.nx()
            s.tree(); s.tree()
        elif tag == 1:
            nu = s.nx()
            for _ in range(nu): s.mark('leafrow', s.p); s.nx()
            s.leaf()
        elif tag == 2: s.fact()
        elif tag == 3: s.mark('local', s.p); s.nx()
        elif tag == 4: s.mark('global', s.p); s.nx()
        else: raise Exception('tag')
def parse(t, n, unit):
    q = P(t, n, unit); q.tree(); assert q.p == len(t), (q.p, len(t)); return q
def main():
    a = sys.argv; nv, cells, sl = read_bundle(a[2]); n = int(a[3]); unit = a[4] == '1'; k = int(a[5])
    t = toks(sl[k][0]); q = parse(t, n, unit)
    if a[1] == 'survey':
        print('slice', k, 'tokens', len(t), {c: len(v) for c, v in q.cat.items()}); return
    cat = a[6]; idx = int(a[7]); oor = cat.endswith('oor'); cat = cat[:-3] if oor else cat
    pos = q.cat[cat][idx]; old = t[pos]
    if cat == 'mult': t[pos] = old + 1
    elif cat == 'rowidx': t[pos] = old + 1
    elif cat == 'leafrow': t[pos] = old + 1
    elif cat == 'dom': t[pos] = old + 1          # point at the next end
    elif cat == 'local': t[pos] = old + 1
    elif cat == 'global': t[pos] = old + 1
    elif cat == 'lid': t[pos] = old + 1
    elif cat == 'facttag': t[pos] = 1 - old       # g -> -1 (or back)
    elif cat == 'split':                          # flip the sign of the split form h (zigzag: toggle low bit)
        for j in range(pos + 1, pos + 1 + q.L): t[j] = t[j] ^ 1 if t[j] > 0 else t[j]
    if oor: t[pos] = 99999
    print('mutated', cat, idx, 'pos', pos, old, '->', t[pos] if cat != 'split' else 'h:=-h')
    nb = b''.join(enc(x) for x in t)
    out = bytearray(enc(0x4e36) + enc(nv) + cells + enc(k+1))
    for j, (sb, nt) in enumerate(sl[:k+1]):
        if j == k: sb, nt = nb, len(t)
        out += enc(len(sb)) + enc(nt) + sb
    open(a[8], 'wb').write(out)
main()
