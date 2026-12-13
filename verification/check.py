"""Independent finite stress tests.  Only the standard library is used.
Not a proof of the unbounded reduction; see the formal theorems.
"""
from collections import defaultdict, deque
from itertools import product

B = range(2)
U, E, A, X = range(4)  # universal, existential, accepting, rejecting
R = 'R'
LABELS = tuple(product(B, B, B))


class DB:
    def __init__(self, vertices, root):
        self.V = tuple(vertices)
        self.r = root
        self.stop, self.mark, self.edges = set(), set(), set()
        self.out = defaultdict(set)
        self.back = defaultdict(set)

    def arc(self, u, l, v):
        self.edges.add((u, l, v))
        self.out[u, l].add(v)
        self.back[v, l].add(u)


def hom(d, t):
    """Exact rooted homomorphism by backtracking, no inference from Bad/Hit."""
    z = {}
    incident = {v: [] for v in d.V}
    for u, l, v in d.edges:
        incident[u].append((l, v, True))
        if u != v:
            incident[v].append((l, u, False))

    if tree(d):
        # Tree CSP: bottom-up sets of all possible images, children independent.
        def possible(x, prev):
            options = {t.r} if x == d.r else set(t.V)
            if x in d.stop:
                options &= t.stop
            if x in d.mark:
                options &= t.mark
            for l, w, forward in incident[x]:
                if w == prev:
                    continue
                neighbors = t.back if forward else t.out
                child = set()
                for y in possible(w, x):
                    child.update(neighbors.get((y, l), ()))
                options &= child
            return options
        return bool(possible(d.r, None))

    def visit():
        if len(z) == len(d.V):
            return True
        x = d.r if not z else max((v for v in d.V if v not in z),
                                   key=lambda v: sum(w in z for _, w, _ in incident[v]))
        options = {t.r} if not z else set(t.V)
        if x in d.stop:
            options &= t.stop
        if x in d.mark:
            options &= t.mark
        for l, w, forward in incident[x]:
            if w == x:
                options = {v for v in options if (v, l, v) in t.edges}
            elif w in z:
                options &= (t.back if forward else t.out).get((z[w], l), set())
        for y in options:
            z[x] = y
            if visit():
                return True
            del z[x]
        return False
    return visit()


def negative():
    n = DB(product((0, 1, None), B), (0, 0))
    for p in n.V:
        if p[0] is None:
            n.stop.add(p)
        if p[1]:
            n.mark.add(p)
        for q in n.V:
            if p[1] == q[1]:
                n.arc(p, R, q)
            for l in LABELS:
                if p[0] is None or q[0] is not None or (l[0] == E and l[2] != p[0]):
                    n.arc(p, l, q)
    return n


NEG = negative()


def bad(d):
    """Finite least fixed point, recording a well-founded derivation."""
    witness = {x: () for x in d.stop}
    old = [(u, l, v) for u, l, v in d.edges if l != R]
    while True:
        before = len(witness)
        candidates = {}
        for u, l, v in old:
            if u in witness or v not in witness:
                continue
            if l[0] == U:
                witness[u] = ((l, v),)
            else:
                candidates[u, l[2]] = (l, v)
                if (u, 1-l[2]) in candidates:
                    witness[u] = (candidates[u, 0], candidates[u, 1])
        if len(witness) == before:
            return witness


def marked_walk(d):
    work = deque([(d.r, [d.r])])
    seen = {d.r}
    while work:
        v, w = work.popleft()
        if v in d.mark:
            return w
        for b in (d.out, d.back):
            for u in b.get((v, R), ()):
                if u not in seen:
                    seen.add(u)
                    work.append((u, w + [u]))
    return None


def stretch(d):
    w = marked_walk(d)
    assert w is not None and len(w) >= 2
    w.extend([w[-2], w[-1]])
    t = DB(range(len(w)), 0)
    t.mark.add(len(w)-1)
    for i, (u, v) in enumerate(zip(w, w[1:])):
        if (u, R, v) in d.edges:
            t.arc(i, R, i+1)
        else:
            t.arc(i+1, R, i)
    assert hom(t, d) and not hom(d, t) and not hom(t, NEG)
    assert tree(t)
    return t


def tree(d):
    # Incidence multigraph: subdivide binary facts and hang unary leaves.
    parent = {x: x for x in d.V}

    def find(x):
        while x != parent[x]:
            x = parent[x]
        return x

    for u, _, v in d.edges:
        x, y = find(u), find(v)
        if x == y:
            return False
        parent[x] = y
    return len({find(x) for x in d.V}) == 1 and bool(d.edges or d.stop or d.mark)


def rooted_obstructions():
    """Every guarded 2-point interpretation, up to Boolean OR of equivalent labels."""
    pairs = tuple(product(B, B))
    old = [(u, (U, u, v), v) for u, v in pairs]
    old += [(1, (E, v ^ b, b), v) for b, v in pairs]
    steps = old + [(u, R, v) for u, v in pairs]
    hits = 0
    for mask in range(1 << len(steps)):
        d = DB(B, 0)
        for k, e in enumerate(steps):
            if mask & (1 << k):
                d.arc(*e)
        for a in range(4):
            d.stop = {i for i in B if a & (1 << i)}
            reject = 0 in bad(d)
            for b in range(4):
                d.mark = {i for i in B if b & (1 << i)}
                hit = marked_walk(d) is not None
                # Try all six choices for vertex 1 directly.
                ok = False
                for y in NEG.V:
                    f = (NEG.r, y)
                    if (all(f[u] in NEG.stop for u in d.stop)
                            and all(f[u] in NEG.mark for u in d.mark)
                            and all((f[u], l, f[v]) in NEG.edges for u, l, v in d.edges)):
                        ok = True
                        break
                assert ok == (not reject and not hit)
                hits += not ok
    print('guarded two-point graphs:', (1 << len(steps))*16, 'negative non-homs:', hits)
    # Without the root guard: an E-0 edge to a reject is enough to block root colour 0.
    d = DB(B, 0)
    d.arc(0, (E, 1, 0), 1)
    d.stop.add(1)
    assert d.r not in bad(d) and marked_walk(d) is None and not hom(d, NEG)
    print('guard necessity: verified')


def zigzags():
    count = 0
    for n in range(1, 9):
        for orientation in product(B, repeat=n):
            d = DB(range(n+1), 0)
            d.mark.add(n)
            for i, a in enumerate(orientation):
                d.arc(i+a, R, i+1-a)
            assert not hom(d, NEG)
            stretch(d)
            count += 1
    print('all oriented paths of lengths 1..8 stretched strictly:', count)


CONFIGS = tuple(product((U, E, A, X), B, tuple(product(B, repeat=2))))


def moves(head_pattern, write_pattern, truth, cycles):
    """Two tape positions. Even if cyclic, finite rejection retains its meaning."""
    table = {}
    for q, h, a, b in product((U, E), B, B, B):
        if q == U:
            j = (head_pattern >> b) & 1
            w = a ^ ((write_pattern >> b) & 1)
            table[q, h, a, b] = E, j, w
        else:
            t = X if truth & (1 << (2*a+b)) else A
            if cycles and b == h:
                t = U
            table[q, h, a, b] = t, 1-h, a ^ b
    return table


def atm(table):
    """Complement of finite rejection, by independent decreasing iteration."""
    transition = {}
    for q, h, w in CONFIGS:
        if q not in (A, X):
            for b in B:
                r, k, a = table[q, h, w[h], b]
                s = list(w)
                s[h] = a
                transition[(q, h, w), b] = (r, k, tuple(s))
    safe = {c for c in CONFIGS if c[0] != X}
    while True:
        save = {c for c in safe if c[0] == A or (all if c[0] == U else any)(
            transition[c, b] in safe for b in B)}
        if safe == save:
            return safe, transition
        safe = save


def positive(table, i):
    d = DB(product((U, E, X, A), B, B, B), None)
    for p in d.V:
        q, h, a, bit = p
        if q == X:
            d.stop.add(p)
        if bit:
            d.mark.add(p)
        for v in d.V:
            if bit == 0 and v[3] == 1:
                d.arc(p, R, v)
        if q in (U, E):
            for read, b in product(B, B):
                if h == i and a != read:
                    continue
                r, k, w = table[q, h, read, b]
                for s in B:
                    d.arc(p, (q, read, b), (r, k, w if i == h else a, s))
    assert len(d.V) == 2*4*2*2
    assert len(d.edges) <= (1 + len(LABELS))*len(d.V)**2
    return d


def synchronized(c, bits=(0, 0)):
    q, h, w = c
    return tuple((q, h, w[i], bits[i]) for i in B)


def cube(d0, d1, transition):
    """Use the closed synchronized subgraph, checking closure against actual tables."""
    g = DB([synchronized(c, z) for c in CONFIGS for z in product(B, B)], None)
    for c in CONFIGS:
        for z in product(B, B):
            p = synchronized(c, z)
            if p[0] in d0.stop and p[1] in d1.stop:
                g.stop.add(p)
            assert (p in g.stop) == (c[0] == X)
            actual = set()
            for l in LABELS:
                for t in product(d0.out.get((p[0], l), ()), d1.out.get((p[1], l), ())):
                    g.arc(p, l, t)
                    actual.add((l, t))
            expected = set()
            if c[0] in (U, E):
                expected = {((c[0], c[2][c[1]], b), synchronized(transition[c, b], t))
                            for b in B for t in product(B, B)}
            assert actual == expected
    return g


def unfold(m, r):
    nodes = []
    d = DB((), 0)

    def visit(x):
        y = len(nodes)
        nodes.append(y)
        if not m[x]:
            d.stop.add(y)
        for l, u in m[x]:
            d.arc(y, l, visit(u))
        return y
    visit(r)
    d.V = tuple(nodes)
    assert tree(d)
    return d


def reduction():
    promise = DB(B, 0)
    promise.arc(0, R, 1)
    promise.mark.add(1)
    assert tree(promise) and not hom(promise, NEG)
    longer = stretch(promise)
    tested = zeros = ones = cycles_checked = 0
    for head, write, truth, cycles in product(range(4), range(4), range(16), B):
        table = moves(head, write, truth, cycles)
        safe, trans = atm(table)
        g = [positive(table, i) for i in B]
        s = cube(*g, trans)
        obs = bad(s)
        for c in CONFIGS:
            for z in product(B, B):
                assert (synchronized(c, z) in obs) == (c not in safe)
                tested += 1
        for tape in product(B, repeat=2):
            c = (U, 0, tape)
            s.r = synchronized(c)
            g[0].r, g[1].r = s.r
            assert all(hom(promise, d) and hom(longer, d) for d in g)
            if cycles:
                cycles_checked += 1
            if c not in safe:
                p = unfold(obs, s.r)
                assert all(hom(p, d) for d in g) and not hom(p, NEG)
                ones += 1
            else:
                zeros += 1
    print('two-cell transition tables: 512; synchronized state/bit checks:', tested)
    print('initial words: finite rejection', ones, 'no finite rejection', zeros,
          'in cyclic-model tests', cycles_checked)


def fibres():
    # A U node above a fork with distinct reads.
    # All independent choices of 12 edges and terminal predicates occur.
    q = DB(range(4), 0)
    q.stop = {2, 3}
    q.arc(0, (U, 1, 0), 1)
    q.arc(1, (E, 0, 0), 2)
    q.arc(1, (E, 1, 1), 3)
    assert tree(q) and not hom(q, NEG)
    # Duplicate all 4 vertices, retaining only one marked answer.
    arcs = sorted((2*u+b, l, 2*v+c) for u, l, v in q.edges for b, c in product(B, B))
    assert len(arcs) == 12
    # Enumerate all 3^7 old-colour choices. Setting every bit to zero
    # loses nothing, since this test suite contains only old facts.
    # Downward closure gives exact negative homomorphism for all 2^16 inputs.
    feasible = bytearray(1 << 16)
    for colors in product((0, 1, None), repeat=7):
        f = [NEG.r] + [(c, 0) for c in colors]
        m = sum(1 << j for j, (u, l, v) in enumerate(arcs) if (f[u], l, f[v]) in NEG.edges)
        m += sum(1 << (12+i) for i in range(4) if f[i+4] in NEG.stop)
        feasible[m] = 1
    for k in range(16):
        for m in range(1 << 16):
            if feasible[m]:
                feasible[m & ~(1 << k)] = 1
    count = reflected = 0
    for mask in range(1 << 12):
        d = DB(range(8), 0)
        for i, arc in enumerate(arcs):
            if mask & (1 << i):
                d.arc(*arc)
        # Explicit map x |-> x // 2 into q.
        assert all((u//2, l, v//2) in q.edges for u, l, v in d.edges)
        for t in range(16):
            d.stop = {4+i for i in range(4) if t & (1 << i)}
            assert all(x//2 in q.stop for x in d.stop)
            # Reverse hom q -> d iff a direct choice of images works.
            back = hom(q, d)
            assert back == (0 in bad(d))
            assert back == (not feasible[mask + (t << 12)])
            count += 1
            reflected += back
    print('pointed two-copy substructures:', count, 'reflections:', reflected)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rooted_obstructions()
    zigzags()
    reduction()
    fibres()
    print('PASS')
