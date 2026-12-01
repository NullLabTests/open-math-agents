import time, pickle

N = 389
K = 20
FULL = (1 << N) - 1

def bit(p): return 1 << p

def build_patterns():
    pats = []
    for d in range(1, (N - 1)//(K-1) + 1):
        for a in range(N):
            if a + (K-1)*d < N:
                m = 0
                for t in range(K):
                    m |= bit(a + t*d)
            else:
                m = bit(0) | bit(1)
            pats.append((a, d, m))
    return pats

PATS = build_patterns()

def completion_mask(q, r):
    if q == r: return 0
    a, d = (q, r-q) if q < r else (r, q-r)
    m = 0
    if a + 2*d < N: m |= bit(a + 2*d)
    if d <= a: m |= bit(a - d)
    if d % 2 == 0: m |= bit(a + d//2)
    return m

def add_red(reds, redmask, A, p):
    if redmask & bit(p):
        return reds, redmask, A
    m = 0
    for q in reds:
        m |= completion_mask(q, p)
    if m & redmask:
        return None
    return tuple(sorted(reds + (p,))), redmask | bit(p), A & ~m

def pop_low(x): return (x & -x).bit_length()-1

def propagate(reds, redmask, A):
    trace = []
    changed = True
    while changed:
        changed = False
        for idx,(a,d,P) in enumerate(PATS):
            rest = P & A
            if rest == 0:
                return ('contr', idx, tuple(trace)), reds, redmask, A
            if rest & (rest-1) == 0:
                p = pop_low(rest)
                if not (redmask & bit(p)):
                    out = add_red(reds, redmask, A, p)
                    if out is None:
                        return ('contr', idx, tuple(trace + [(p, idx)])), reds, redmask, A
                    reds, redmask, A = out
                    trace.append((p, idx))
                    changed = True
                    break
    return (None, None, tuple(trace)), reds, redmask, A

def choose_branch(redmask, A):
    avail = A & ~redmask
    if avail == 0:
        return None
    best = None
    best_key = None
    for idx,(a,d,P) in enumerate(PATS):
        rest = P & avail
        c = rest.bit_count()
        if c == 0 or c == 1:
            continue
        x = rest
        while x:
            lsb = x & -x
            p = lsb.bit_length()-1
            x ^= lsb
            key = (c, -p)
            if best_key is None or key < best_key:
                best_key = key
                best = p
    if best is None:
        return pop_low(avail)
    return best

stats = {'nodes':0,'contr':0,'forces':0,'splits':0,'memo':0}

def solve(reds, redmask, A, depth=0, max_depth=300, failed=None):
    stats['nodes'] += 1
    if depth > max_depth:
        return None
    key = (redmask, A)
    if failed is not None and key in failed:
        stats['memo'] += 1
        return None
    (status, idx, trace), reds2, rm2, A2 = propagate(reds, redmask, A)
    stats['forces'] += len(trace)
    if status == 'contr':
        stats['contr'] += 1
        return {'kind':'contr','idx':idx,'trace':trace,'reds':reds2,'redmask':rm2,'A':A2}
    reds, redmask, A = reds2, rm2, A2
    p = choose_branch(redmask, A)
    if p is None:
        return None
    stats['splits'] += 1
    out = add_red(reds, redmask, A, p)
    left = None
    if out is not None:
        rr, rmr, rA = out
        left = solve(rr, rmr, rA, depth+1, max_depth, failed)
    if left is not None:
        return {'kind':'split','p':p,'trace':trace,'reds':reds,'redmask':redmask,'A':A,'left':left,'right':None}
    right = solve(reds, redmask, A & ~bit(p), depth+1, max_depth, failed)
    if right is not None:
        return {'kind':'split','p':p,'trace':trace,'reds':reds,'redmask':redmask,'A':A,'left':None,'right':right}
    if failed is not None:
        failed.add(key)
    return None

def initial(j):
    c = 194 - j
    lo = 195 - j
    hi = 194 + j
    blue = ((1 << (hi-lo)) - 1) << lo if hi > lo else 0
    A = FULL & ~blue
    return (c,), bit(c), A
