import os
import sys

GEO = {}
CNT = [bin(i).count("1") for i in range(256)]
MINV = [0] * 256
MAXV = [0] * 256
for _m in range(1, 256):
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
        cell_units = []
        for r in range(N):
            for c in range(N):
                cell_units.append((r, N + c))
        FULL = (1 << N) - 1
        gt = [FULL ^ ((1 << v) - 1) for v in range(9)]
        lt = [((1 << (v - 1)) - 1) if v >= 1 else 0 for v in range(9)]
        g = (tuple(peers), tuple(units), tuple(cell_units), FULL, gt, lt)
        GEO[N] = g
    return g


def propagate(d, fired, stack, peers, units, cell_units, ineq_adj, FULL, gt, lt, N):
    _MINV = MINV
    _MAXV = MAXV
    nc = N * N
    inq = bytearray(nc)
    dirty = bytearray(2 * N)
    for x in stack:
        inq[x] = 1
        ux = cell_units[x]
        dirty[ux[0]] = 1
        dirty[ux[1]] = 1
    while True:
        while stack:
            x = stack.pop()
            inq[x] = 0
            m = d[x]
            if m == 0:
                return False
            adj = ineq_adj[x]
            if adj:
                while True:
                    old = m
                    for y, x_smaller in adj:
                        my = d[y]
                        if x_smaller:
                            ny = my & gt[_MINV[m]]
                            if ny != my:
                                if ny == 0:
                                    return False
                                d[y] = ny
                                my = ny
                                uy = cell_units[y]
                                dirty[uy[0]] = 1
                                dirty[uy[1]] = 1
                                if not inq[y]:
                                    inq[y] = 1
                                    stack.append(y)
                            nx = m & lt[_MAXV[my]]
                            if nx != m:
                                if nx == 0:
                                    return False
                                d[x] = nx
                                m = nx
                        else:
                            ny = my & lt[_MAXV[m]]
                            if ny != my:
                                if ny == 0:
                                    return False
                                d[y] = ny
                                my = ny
                                uy = cell_units[y]
                                dirty[uy[0]] = 1
                                dirty[uy[1]] = 1
                                if not inq[y]:
                                    inq[y] = 1
                                    stack.append(y)
                            nx = m & gt[_MINV[my]]
                            if nx != m:
                                if nx == 0:
                                    return False
                                d[x] = nx
                                m = nx
                    if m == old:
                        break
                    ux = cell_units[x]
                    dirty[ux[0]] = 1
                    dirty[ux[1]] = 1
            if m & (m - 1) == 0 and not fired[x]:
                fired[x] = 1
                bit = m
                for p in peers[x]:
                    dp = d[p]
                    if dp & bit:
                        ndp = dp ^ bit
                        if ndp == 0:
                            return False
                        d[p] = ndp
                        up = cell_units[p]
                        dirty[up[0]] = 1
                        dirty[up[1]] = 1
                        if not inq[p]:
                            inq[p] = 1
                            stack.append(p)
        progress = False
        for ui in range(2 * N):
            if not dirty[ui]:
                continue
            dirty[ui] = 0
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
                            uc = cell_units[cell]
                            dirty[uc[0]] = 1
                            dirty[uc[1]] = 1
                            if not inq[cell]:
                                inq[cell] = 1
                                stack.append(cell)
                            progress = True
        if not stack and not progress:
            return True


def solve_one(N, givens, ineq_pairs):
    peers, units, cell_units, FULL, gt, lt = geo(N)
    nc = N * N
    ineq_adj = [[] for _ in range(nc)]
    indeg = [0] * nc
    for a, b in ineq_pairs:
        ineq_adj[a].append((b, True))
        ineq_adj[b].append((a, False))
        indeg[b] += 1
    deg = [len(x) for x in ineq_adj]
    lower = [1] * nc
    order = []
    stack0 = [i for i in range(nc) if indeg[i] == 0]
    while stack0:
        x = stack0.pop()
        order.append(x)
        lx = lower[x] + 1
        for y, x_smaller in ineq_adj[x]:
            if x_smaller:
                if lower[y] < lx:
                    lower[y] = lx
                indeg[y] -= 1
                if indeg[y] == 0:
                    stack0.append(y)
    upper = [N] * nc
    for x in reversed(order):
        ux = upper[x] - 1
        for y, y_smaller in ineq_adj[x]:
            if not y_smaller and upper[y] > ux:
                upper[y] = ux
    d = [FULL] * nc
    for i in range(nc):
        lo = lower[i]
        hi = upper[i]
        if lo > 1 or hi < N:
            d[i] = ((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1)
    for i, gv in enumerate(givens):
        if gv:
            d[i] = 1 << (gv - 1)
    _CNT = CNT
    sys.setrecursionlimit(10000)

    def rec(dd, fired, open_cells):
        if not open_cells:
            return dd
        best = -1
        bestc = 100
        bestdeg = -1
        for i in open_cells:
            c = _CNT[dd[i]]
            if c < bestc or (c == bestc and deg[i] > bestdeg):
                best = i
                bestc = c
                bestdeg = deg[i]
        m = dd[best]
        bits = []
        mm = m
        while mm:
            b = mm & -mm
            bits.append(b)
            mm ^= b
        bits.reverse()
        for b in bits:
            d2 = dd[:]
            d2[best] = b
            f2 = bytearray(fired)
            if propagate(d2, f2, [best], peers, units, cell_units, ineq_adj, FULL, gt, lt, N):
                no = [i for i in open_cells if _CNT[d2[i]] > 1]
                r = rec(d2, f2, no)
                if r is not None:
                    return r
        return None

    fired = bytearray(nc)
    init_stack = [i for i in range(nc) if d[i] != FULL]
    if not propagate(d, fired, init_stack, peers, units, cell_units, ineq_adj, FULL, gt, lt, N):
        return d
    open_cells = [i for i in range(nc) if _CNT[d[i]] > 1]
    r = rec(d, fired, open_cells)
    return r if r is not None else d


def solve_all(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    t = nums[0]
    idx = 1
    out = []
    S = ("", "1", "2", "3", "4", "5", "6", "7", "8")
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
        for r in range(N):
            base = r * N
            out.append(" ".join(S[MAXV[sol[base + c]]] for c in range(N)))
    return ("\n".join(out) + "\n").encode()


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
