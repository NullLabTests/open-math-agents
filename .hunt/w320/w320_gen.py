import pickle

BASE = '/tmp/opencode'

PAT_CONTR = 0
PAT_FORCE = 65536
BRANCH = 2097152

COMPAT = r'''import OMAReductions.R_Green14_W_3_20_R1

namespace OMA.W320Cert

def full : Nat := 2 ^ 389 - 1

def decode (table : Array Nat) (i : Nat) : Nat :=
  (table[i / 32]! >>> (24 * (i % 32))) % 16777216

def bluePattern (a d : Nat) : Nat :=
  (List.range 20).foldr (fun t m => (1 <<< (a + t * d)) ||| m) 0

def bases : Array Nat := #[__BASES__]

lemma base_correct : ∀ d : Fin 21, bases[d.val]! = bluePattern 0 d.val := by decide +kernel

structure Catalog where
  size : Nat
  mask : Nat → Nat

def pats : Catalog := ⟨65536, fun i =>
  let d := i / 389 + 1
  let a := i % 389
  if i < 7780 ∧ a + 19 * d < 389 then (bases[d]! <<< a) else bases[1]!⟩

def Mono (r : Fin 389 → Bool) := ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧
  a.val + (if b then 2 else 19) * d.val < 389 ∧
  ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) →
    r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

def Red (r : Fin 389 → Bool) (n : Nat) := n < 389 ∧ r (Fin.ofNat 389 n) = true

lemma noTriple_of_not_mono {r : Fin 389 → Bool} (hn : ¬ Mono r) :
    ∀ a d, 0 < d → Red r a → Red r (a + d) → Red r (a + 2 * d) → False := by
  intro a d hd h0 h1 h2
  apply hn
  refine ⟨true, ⟨a, h0.1⟩, ⟨d, by omega⟩, hd, h2.1, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  have ht' : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases ht' with h | h | h
  · simpa [h] using h0.2
  · simpa [h, Nat.add_assoc, Nat.mul_add] using h1.2
  · simpa [h, Nat.add_assoc, Nat.mul_add, two_mul] using h2.2

def extra (x y : Nat) : Nat :=
  let a := min x y
  let d := max x y - a
  if d = 0 then 0 else
    (1 <<< (a + 2 * d)) ||| (if d ≤ a then 1 <<< (a - d) else 0) |||
      (if d % 2 = 0 then 1 <<< (a + d / 2) else 0)

lemma extra_safe {r : Fin 389 → Bool} (hn : ¬ Mono r) {x y t : Nat}
    (hx : Red r x) (hy : Red r y) (ht : Red r t) :
    (extra x y).testBit t = false := by
  have hnt := noTriple_of_not_mono (r:=r) hn
  suffices ordered : ∀ a d : Nat, 0 < d → Red r a → Red r (a + d) →
      t ≠ a + 2 * d ∧ (d ≤ a → t ≠ a - d) ∧ (d % 2 = 0 → t ≠ a + d / 2) by
    unfold extra
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
      dsimp only
      by_cases hz : y - x = 0
      · simp [hz]
      have hb : Red r (x + (y - x)) := by simpa [Nat.add_sub_of_le hxy] using hy
      obtain ⟨h₁, h₂, h₃⟩ := ordered x (y - x) (by omega) hx hb
      split_ifs <;> simp_all [Nat.shiftLeft_eq, Nat.testBit_two_pow] <;> omega
    · rw [min_eq_right hyx, max_eq_left hyx]
      dsimp only
      by_cases hz : x - y = 0
      · simp [hz]
      have hb : Red r (y + (x - y)) := by simpa [Nat.add_sub_of_le hyx] using hx
      obtain ⟨h₁, h₂, h₃⟩ := ordered y (x - y) (by omega) hy hb
      split_ifs <;> simp_all [Nat.shiftLeft_eq, Nat.testBit_two_pow] <;> omega
  intro a d hd ha hb
  refine ⟨fun he => hnt a d hd ha hb (he ▸ ht), ?_, ?_⟩
  · intro hle he
    apply hnt (a - d) d hd (he ▸ ht)
    · simpa [Nat.sub_add_cancel hle] using ha
    · convert hb using 1 <;> omega
  · intro heven he
    apply hnt a (d / 2) (by omega) ha (he ▸ ht)
    convert hb using 1 <;> omega

def removeMask (allowed bad : Nat) : Nat := allowed ^^^ (allowed &&& bad)

lemma remove_safe {a b t : Nat} (ha : a.testBit t = true) (hb : b.testBit t = false) :
    (removeMask a b).testBit t = true := by simp [removeMask, Nat.testBit_xor, ha, hb]

def afterRed (red : List Nat) (allowed p : Nat) : Nat :=
  removeMask allowed (red.foldr (fun q m => extra p q ||| m) 0)

lemma after_safe {r : Fin 389 → Bool} (hn : ¬ Mono r) {red : List Nat} {a p t : Nat}
    (hr : ∀ x ∈ red, Red r x) (hp : Red r p) (ht : Red r t) (ha : a.testBit t = true) :
    (afterRed red a p).testBit t = true := by
  apply remove_safe ha
  induction red with
  | nil => simp
  | cons q xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, extra_safe hn hp (hr q (by simp)) ht]
    simpa using ih fun x hx => hr x (by simp [hx])

lemma pattern_has {t : Nat} (ht : t < 20) (a d : Nat) :
    (bluePattern a d).testBit (a + t * d) = true := by
  suffices ∀ xs : List Nat, t ∈ xs →
      (xs.foldr (fun i m : Nat => (1 <<< (a + i * d)) ||| m) 0).testBit (a + t * d) = true from
    this _ (List.mem_range.mpr ht)
  intro xs
  induction xs with
  | nil => simp
  | cons u xs ih =>
    intro hm
    rcases List.mem_cons.mp hm with rfl | h
    · simp [Nat.shiftLeft_eq]
    · simp [ih h]

lemma shifted_hit {r : Fin 389 → Bool} (hn : ¬ Mono r) {a d : Nat}
    (hd : 0 < d) (hb : a + 19 * d < 389) :
    ∃ x, ((bases[d]!) <<< a).testBit x = true ∧ Red r x := by
  by_contra! bad
  apply hn
  refine ⟨false, ⟨a, by omega⟩, ⟨d, by omega⟩, hd, hb, ?_⟩
  intro t ht
  have ht' : t.val ≤ 19 := by omega
  have hbound : a + t.val * d < 389 := by
    have := Nat.mul_le_mul_right d ht'
    omega
  have hbit : ((bases[d]!) <<< a).testBit (a + t.val * d) = true := by
    rw [base_correct ⟨d, by omega⟩]
    simpa [Nat.testBit_shiftLeft, Nat.le_add_right] using pattern_has t.isLt 0 d
  exact Bool.eq_false_iff.mpr fun h => bad _ hbit ⟨hbound, h⟩

def Hits (R : Nat → Prop) := ∀ i, i < pats.size → ∃ t, (pats.mask i).testBit t = true ∧ R t

lemma all_hit {r : Fin 389 → Bool} (hn : ¬ Mono r) : Hits (Red r) := by
  intro i hi
  dsimp only [pats]
  by_cases h : i < 7780 ∧ i % 389 + 19 * (i / 389 + 1) < 389
  · exact shifted_hit hn (by omega) (by omega)
  · have hb : 0 + 19 * 1 < 389 := by decide
    simpa using shifted_hit hn (a:=0) (d:=1) (by decide) hb

def walk (tape : Array Nat) : Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _ => false
  | gas + 1, i, red, allowed =>
    let z := decode tape i
    if z < 65536 then
      (pats.mask z &&& allowed) == 0
    else if z < 131072 then
      let idx := z - 65536
      let rest := pats.mask idx &&& allowed
      if rest == 0 then false else
        (rest == (1 <<< rest.log2)) &&
          walk tape gas (i + 1) (rest.log2 :: red) (afterRed red allowed rest.log2)
    else if z < 2097152 then false
    else if z < 4194304 then
      let p := (z - 2097152) % 512
      let j := (z - 2097152) / 512
      walk tape gas (i + 1) (p :: red) (afterRed red allowed p) &&
        walk tape gas j red (removeMask allowed (1 <<< p))
    else false

lemma walk_sound {r : Fin 389 → Bool} (hn : ¬ Mono r) (hit : Hits (Red r))
    (tape : Array Nat) (gas i : Nat) (red : List Nat) (a : Nat)
    (hr : ∀ x ∈ red, Red r x) (ha : ∀ x, Red r x → a.testBit x = true) :
    walk tape gas i red a ≠ true := by
  induction gas generalizing i red a with
  | zero => simp [walk]
  | succ gas ih =>
    intro hw
    simp only [walk] at hw
    split at hw
    · obtain ⟨t, hbit, ht⟩ := hit _ (by dsimp only [pats]; omega)
      have hrest : (pats.mask (decode tape i) &&& a).testBit t = true := by
        simp [hbit, ha t ht]
      simp only [beq_iff_eq] at hw
      rw [hw] at hrest
      simp at hrest
    · split at hw
      · simp at hw
      · simp only [Bool.and_eq_true] at hw
        obtain ⟨hpow, hs⟩ := hw
        have hidx : decode tape i - 65536 < pats.size := by dsimp only [pats]; omega
        obtain ⟨t, hbit, ht⟩ := hit _ hidx
        have hrest : (pats.mask (decode tape i - 65536) &&& a).testBit t = true := by
          simp [hbit, ha t ht]
        have heq := beq_iff_eq.mp hpow
        rw [heq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hrest
        have he : (pats.mask (decode tape i - 65536) &&& a).log2 = t := of_decide_eq_true hrest
        apply ih _ _ _ (by omega) _ _ hs
        · intro x hx
          rcases List.mem_cons.mp hx with hx' | hx
          · simpa [hx', he] using ht
          · exact hr _ hx
        · intro x hx
          exact after_safe hn (fun x hx => hr x hx) (he.symm ▸ ht) hx (ha x hx)
    · split at hw
      · simp at hw
      · split at hw
        · simp only [Bool.and_eq_true] at hw
          obtain ⟨hl, hh⟩ := hw
          by_cases hp : Red r ((decode tape i - 2097152) % 512)
          · apply ih _ _ _ (by omega) _ _ hl
            · intro x hx
              rcases List.mem_cons.mp hx with hx' | hx
              · simpa [hx'] using hp
              · exact hr _ hx
            · intro x hx
              exact after_safe hn (fun x hx => hr x hx) hp hx (ha x hx)
          · apply ih _ _ _ (by omega) _ _ hh
            intro x hx
            apply remove_safe (ha x hx)
            simp [Nat.shiftLeft_eq, show (decode tape i - 2097152) % 512 ≠ x by
              intro h
              subst x
              exact hp hx]
        · simp at hw

def blueInterior (j : Nat) : Nat :=
  if 195 - j < 194 + j then ((1 <<< ((194 + j) - (195 - j))) - 1) <<< (195 - j) else 0

def allowed (j : Nat) : Nat := full ^^^ blueInterior j

lemma blueInterior_spec : ∀ j ≤ 10, ∀ x < 389,
    (blueInterior j).testBit x = true ↔ 195 - j ≤ x ∧ x < 194 + j := by decide +kernel

lemma full_spec : ∀ x < 389, full.testBit x = true := by decide +kernel

__TAPES__

__CERTS__

__TARGET__

end OMA.W320Cert
'''

CERT = r'''lemma cert{k} {{r : Fin 389 → Bool}} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - {k})) = true)
    (hblue : ∀ i : Fin 389, 194 - {k} < i.val → i.val < 194 + {k} → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - {k}], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed {k}).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior {k}).testBit x = true
    · have hbnd := (blueInterior_spec {k} (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape{k} 400 0 [194 - {k}] (allowed {k}) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape{k} 400 0 [194 - {k}] (allowed {k}) hr ha hw
'''


def instrs(tree):
    out = []

    def emit(t):
        if t is None:
            return
        for p, idx in t.get('trace', ()):
            out.append(('force', idx, p))
        if t.get('kind') == 'contr':
            out.append(('contr', t['idx'], None))
            return
        right = len(out) + 1
        out.append(('branch', t['p'], right))
        emit(t.get('left'))
        emit(t.get('right'))

    emit(tree)
    return out


def encode(ins):
    zs = []
    for kind, a, b in ins:
        if kind == 'contr':
            zs.append(PAT_CONTR + a)
        elif kind == 'force':
            zs.append(PAT_FORCE + a)
        else:
            zs.append(BRANCH + a + 512 * b)
    words = []
    for start in range(0, len(zs), 32):
        w = 0
        for q, z in enumerate(zs[start:start + 32]):
            w |= z << (24 * q)
        words.append(hex(w))
    return zs, ', '.join(words)


def target_block(name, lo, hi):
    lines = [f'theorem OMA.solution : OMA.R_Green14_W_3_20_R1.{name} := by',
             '  intro r j hjlo hjhi hred hblue',
             '  by_contra hn']

    def emit(k, indent):
        pad = '  ' * indent
        if k == 11:
            lines.append(pad + 'omega')
            return
        lines.append(pad + f'by_cases h{k} : j.val = {k}')
        lines.append(pad + f'· have hjEq : j = ⟨{k}, by decide⟩ := Fin.ext h{k}')
        lines.append(pad + '  subst j')
        if lo <= k <= hi:
            lines.append(pad + f'  exact cert{k} (r:=r) hn (by simpa using hred) (by simpa using hblue)')
        else:
            lines.append(pad + '  omega')
        emit(k + 1, indent)

    emit(0, 1)
    return '\n'.join(lines)


def build(name, lo, hi):
    bases = []
    for d in range(21):
        m = 0
        if d > 0:
            for t in range(20):
                m |= 1 << (t * d)
        bases.append(hex(m))
    tapes = []
    certs = []
    for k in range(11):
        tree = pickle.load(open(f'{BASE}/w320_tree_j{k}.pkl', 'rb'))
        ins = instrs(tree)
        zs, words = encode(ins)
        tapes.append(f'def tape{k} : Array Nat := #[{words}]')
        certs.append(CERT.format(k=k))
    code = (COMPAT.replace('__BASES__', ', '.join(bases))
                  .replace('__TAPES__', '\n\n'.join(tapes))
                  .replace('__CERTS__', '\n\n'.join(certs))
                  .replace('__TARGET__', target_block(name, lo, hi)))
    path = f'/workspaces/open-math-agents/proofs/Green14.W_3_20.R1.{name}.lean'
    open(path, 'w').write(code)
    print(path, len(code.splitlines()), 'lines', len(code), 'bytes')


if __name__ == '__main__':
    build('H1', 0, 2)
    build('H2', 3, 5)
    build('H3', 6, 10)
