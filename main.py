import os
import sys

sys.setrecursionlimit(10000)

GEO = {}
CNT = [bin(i).count("1") for i in range(512)]
MINV = [0] * 512
MAXV = [0] * 512
for _m in range(1, 512):
    MINV[_m] = (_m & -_m).bit_length()
    MAXV[_m] = _m.bit_length()


def geo(N):
    g = GEO.get(N)
    if g is None:
        peers = []
        for r in range(N):
            for c in range(N):
                ps = []
                base = r * N
                for cc in range(N):
                    if cc != c:
                        ps.append(base + cc)
                for rr in range(N):
                    if rr != r:
                        ps.append(rr * N + c)
                peers.append(tuple(ps))
        units = []
        for r in range(N):
            units.append(tuple(r * N + c for c in range(N)))
        for c in range(N):
            units.append(tuple(r * N + c for r in range(N)))
        cu0 = []
        cu1 = []
        dmask = []
        for r in range(N):
            for c in range(N):
                cu0.append(r)
                cu1.append(N + c)
                dmask.append((1 << r) | (1 << (N + c)))
        FULL = (1 << N) - 1
        gt = [FULL ^ ((1 << v) - 1) for v in range(10)]
        lt = [((1 << (v - 1)) - 1) if v >= 1 else 0 for v in range(10)]
        gtmin = [gt[MINV[m]] if m else FULL for m in range(512)]
        ltmax = [lt[MAXV[m]] for m in range(512)]
        g = (tuple(peers), tuple(units), tuple(cu0), tuple(cu1), tuple(dmask), FULL, gtmin, ltmax)
        GEO[N] = g
    return g


def propagate(d, fired, openc, stack, peers, units, cu0, cu1, dmask, lt_adj, gt_adj, FULL, gtmin, ltmax, N):
    _MINV = MINV
    _MAXV = MAXV
    nc = N * N
    inq = bytearray(nc)
    dirty = 0
    pop = stack.pop
    append = stack.append
    for x in stack:
        inq[x] = 1
        dirty |= dmask[x]
    # A cell joins the stack only when its min/max bound moved: inequality
    # tightening reads bounds alone, and shrinking to a singleton always
    # moves a bound, so middle-value removals need no stack visit (the
    # dirty-unit scan still sees them). Dirty units ride in an int bitmask.
    # Units with at most two open cells cannot hold a hidden single (their
    # open masks are forced to the two remaining values), so their scan is
    # skipped; openc tracks open cells per unit.
    while True:
        while stack:
            x = pop()
            inq[x] = 0
            m = d[x]
            if m == 0:
                return False
            la = lt_adj[x]
            ga = gt_adj[x]
            m0 = m
            if la or ga:
                while True:
                    old = m
                    if la:
                        g = gtmin[m]
                        for y in la:
                            my = d[y]
                            ny = my & g
                            if ny != my:
                                if ny == 0:
                                    return False
                                d[y] = ny
                                dirty |= dmask[y]
                                if ny & (ny - 1) == 0:
                                    openc[cu0[y]] -= 1
                                    openc[cu1[y]] -= 1
                                if (my & -my) != (ny & -ny) or my.bit_length() != ny.bit_length():
                                    if not inq[y]:
                                        inq[y] = 1
                                        append(y)
                                my = ny
                            nx = m & ltmax[my]
                            if nx != m:
                                if nx == 0:
                                    return False
                                d[x] = nx
                                if nx & (nx - 1) == 0:
                                    openc[cu0[x]] -= 1
                                    openc[cu1[x]] -= 1
                                m = nx
                                g = gtmin[m]
                    if ga:
                        l = ltmax[m]
                        for y in ga:
                            my = d[y]
                            ny = my & l
                            if ny != my:
                                if ny == 0:
                                    return False
                                d[y] = ny
                                dirty |= dmask[y]
                                if ny & (ny - 1) == 0:
                                    openc[cu0[y]] -= 1
                                    openc[cu1[y]] -= 1
                                if (my & -my) != (ny & -ny) or my.bit_length() != ny.bit_length():
                                    if not inq[y]:
                                        inq[y] = 1
                                        append(y)
                                my = ny
                            nx = m & gtmin[my]
                            if nx != m:
                                if nx == 0:
                                    return False
                                d[x] = nx
                                if nx & (nx - 1) == 0:
                                    openc[cu0[x]] -= 1
                                    openc[cu1[x]] -= 1
                                m = nx
                                l = ltmax[m]
                    if m == old:
                        break
                if m != m0:
                    dirty |= dmask[x]
            if m & (m - 1) == 0 and not fired[x]:
                fired[x] = 1
                mm1 = m - 1
                mb = m.bit_length()
                for p in peers[x]:
                    dp = d[p]
                    if dp & m:
                        ndp = dp ^ m
                        if ndp == 0:
                            return False
                        d[p] = ndp
                        dirty |= dmask[p]
                        if ndp & (ndp - 1) == 0:
                            openc[cu0[p]] -= 1
                            openc[cu1[p]] -= 1
                        if ndp & (ndp - 1) == 0 or ((dp & mm1 == 0 or dp >> mb == 0) and (lt_adj[p] or gt_adj[p])):
                            if not inq[p]:
                                inq[p] = 1
                                append(p)
        progress = False
        while dirty:
            ui = (dirty & -dirty).bit_length() - 1
            dirty &= dirty - 1
            if openc[ui] <= 2:
                continue
            unit = units[ui]
            once = 0
            twice = 0
            for cell in unit:
                mm = d[cell]
                twice |= once & mm
                once |= mm
            if once != FULL:
                return False
            cand = once & ~twice
            if cand:
                for cell in unit:
                    h = d[cell] & cand
                    if h:
                        if h & (h - 1):
                            return False
                        if d[cell] != h:
                            d[cell] = h
                            openc[cu0[cell]] -= 1
                            openc[cu1[cell]] -= 1
                            dirty |= dmask[cell]
                            if not inq[cell]:
                                inq[cell] = 1
                                append(cell)
                            progress = True
        if not stack and not progress:
            return True


def solve_one(N, givens, ineq_pairs):
    peers, units, cu0, cu1, dmask, FULL, gtmin, ltmax = geo(N)
    nc = N * N
    lt_adj = [None] * nc
    gt_adj = [None] * nc
    indeg = [0] * nc
    involved = []
    seen_inv = bytearray(nc)
    for a, b in ineq_pairs:
        la = lt_adj[a]
        if la is None:
            lt_adj[a] = [b]
        else:
            la.append(b)
        ga = gt_adj[b]
        if ga is None:
            gt_adj[b] = [a]
        else:
            ga.append(a)
        indeg[b] += 1
        if not seen_inv[a]:
            seen_inv[a] = 1
            involved.append(a)
        if not seen_inv[b]:
            seen_inv[b] = 1
            involved.append(b)
    deg = [0] * nc
    lower = [1] * nc
    order = []
    st = []
    for i in involved:
        la = lt_adj[i]
        ga = gt_adj[i]
        deg[i] = (len(la) if la else 0) + (len(ga) if ga else 0)
        if indeg[i] == 0:
            st.append(i)
    while st:
        x = st.pop()
        order.append(x)
        lx = lower[x] + 1
        la = lt_adj[x]
        if la:
            for y in la:
                if lower[y] < lx:
                    lower[y] = lx
                indeg[y] -= 1
                if indeg[y] == 0:
                    st.append(y)
    upper = [N] * nc
    for x in reversed(order):
        ux = upper[x] - 1
        ga = gt_adj[x]
        if ga:
            for y in ga:
                if upper[y] > ux:
                    upper[y] = ux
    d = [FULL] * nc
    for i in involved:
        lo = lower[i]
        hi = upper[i]
        if lo > 1 or hi < N:
            d[i] = ((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1)
    # Only givens seed the stack: bound-restricted cells are already
    # arc-consistent with each other by the DAG longest-path bounds, so
    # they only need a visit once a given (or a later tightening) moves
    # one of their neighbours' bounds.
    _CNT = CNT
    init_stack = []
    openc = [0] * (2 * N)
    for i, gv in enumerate(givens):
        if gv:
            d[i] = 1 << (gv - 1)
            init_stack.append(i)
        elif _CNT[d[i]] > 1:
            openc[cu0[i]] += 1
            openc[cu1[i]] += 1

    def rec(dd, fired, openc, open_cells, best):
        if best < 0:
            return dd
        m = dd[best]
        bits = []
        mm = m
        while mm:
            b = mm & -mm
            bits.append(b)
            mm ^= b
        la = lt_adj[best]
        ga = gt_adj[best]
        if (len(la) if la else 0) <= (len(ga) if ga else 0):
            bits.reverse()
        for b in bits:
            d2 = dd[:]
            d2[best] = b
            f2 = bytearray(fired)
            o2 = openc[:]
            o2[cu0[best]] -= 1
            o2[cu1[best]] -= 1
            if propagate(d2, f2, o2, [best], peers, units, cu0, cu1, dmask, lt_adj, gt_adj, FULL, gtmin, ltmax, N):
                no = []
                nbest = -1
                nbestc = 100
                nbestdeg = -1
                for i in open_cells:
                    c = _CNT[d2[i]]
                    if c > 1:
                        no.append(i)
                        if c < nbestc or (c == nbestc and deg[i] > nbestdeg):
                            nbest = i
                            nbestc = c
                            nbestdeg = deg[i]
                r = rec(d2, f2, o2, no, nbest)
                if r is not None:
                    return r
        return None

    fired = bytearray(nc)
    # Sweep initial singleton values out of their units in bulk, then
    # let propagate handle the rest; swept singletons are marked fired
    # so they do not fire again peer by peer.
    in_init = bytearray(nc)
    for i in init_stack:
        in_init[i] = 1
    for ui in range(2 * N):
            unit = units[ui]
            B = 0
            for cell in unit:
                mm = d[cell]
                if mm & (mm - 1) == 0:
                    B |= mm
                    fired[cell] = 1
            if B:
                nB = ~B
                for cell in unit:
                    mm = d[cell]
                    if mm & B and mm & (mm - 1):
                        nm = mm & nB
                        if nm == 0:
                            return d
                        d[cell] = nm
                        if nm & (nm - 1) == 0:
                            openc[cu0[cell]] -= 1
                            openc[cu1[cell]] -= 1
                            if not in_init[cell]:
                                in_init[cell] = 1
                                init_stack.append(cell)
                        elif (mm & -mm) != (nm & -nm) or mm.bit_length() != nm.bit_length():
                            if (lt_adj[cell] or gt_adj[cell]) and not in_init[cell]:
                                in_init[cell] = 1
                                init_stack.append(cell)
    if not propagate(d, fired, openc, init_stack, peers, units, cu0, cu1, dmask, lt_adj, gt_adj, FULL, gtmin, ltmax, N):
        return d
    open_cells = []
    best = -1
    bestc = 100
    bestdeg = -1
    for i in range(nc):
        c = _CNT[d[i]]
        if c > 1:
            open_cells.append(i)
            if c < bestc or (c == bestc and deg[i] > bestdeg):
                best = i
                bestc = c
                bestdeg = deg[i]
    r = rec(d, fired, openc, open_cells, best)
    return r if r is not None else d


def solve_all(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    t = nums[0]
    idx = 1
    out = []
    S = ("", "1", "2", "3", "4", "5", "6", "7", "8", "9")
    for _ in range(t):
        N = nums[idx]
        K = nums[idx + 1]
        idx += 2
        nc = N * N
        givens = nums[idx:idx + nc]
        idx += nc
        pairs = []
        for _ in range(K):
            r1 = nums[idx]
            c1 = nums[idx + 1]
            r2 = nums[idx + 2]
            c2 = nums[idx + 3]
            idx += 4
            pairs.append((r1 * N + c1, r2 * N + c2))
        sol = solve_one(N, givens, pairs)
        vb = bytes(MAXV[m] + 48 for m in sol)
        buf = bytearray(b" " * (2 * nc))
        buf[0::2] = vb
        buf[2 * N - 1::2 * N] = b"\n" * N
        out.append(bytes(buf))
    return b"".join(out)


def main():
    idir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    odir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    try:
        files = os.listdir(idir)
    except OSError:
        files = []
    if files:
        f = files[0]
        with open(idir + "/" + f, "rb") as fh:
            data = fh.read()
        res = solve_all(data)
        oname = f[:-3] + ".out" if f.endswith(".in") else f + ".out"
        with open(odir + "/" + oname, "wb") as fh:
            fh.write(res)
    else:
        data = sys.stdin.buffer.read()
        sys.stdout.buffer.write(solve_all(data))


if __name__ == "__main__":
    main()
