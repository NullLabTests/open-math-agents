import OMAReductions.R_Green14_W_3_20_R1

namespace OMA.W320Cert

def full : Nat := 2 ^ 389 - 1

def decode (table : Array Nat) (i : Nat) : Nat :=
  (table[i / 32]! >>> (24 * (i % 32))) % 16777216

def bluePattern (a d : Nat) : Nat :=
  (List.range 20).foldr (fun t m => (1 <<< (a + t * d)) ||| m) 0

def bases : Array Nat := #[0x0, 0xfffff, 0x5555555555, 0x249249249249249, 0x11111111111111111111, 0x842108421084210842108421, 0x41041041041041041041041041041, 0x2040810204081020408102040810204081, 0x101010101010101010101010101010101010101, 0x8040201008040201008040201008040201008040201, 0x401004010040100401004010040100401004010040100401, 0x20040080100200400801002004008010020040080100200400801, 0x1001001001001001001001001001001001001001001001001001001001, 0x80040020010008004002001000800400200100080040020010008004002001, 0x4001000400100040010004001000400100040010004001000400100040010004001, 0x200040008001000200040008001000200040008001000200040008001000200040008001, 0x10001000100010001000100010001000100010001000100010001000100010001000100010001, 0x800040002000100008000400020001000080004000200010000800040002000100008000400020001, 0x40001000040001000040001000040001000040001000040001000040001000040001000040001000040001, 0x2000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001, 0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001]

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

def tape0 : Array Nat := #[0x146010144201b64201966201767201569201376201178200f79200d7b200b7f200981200782200584200201]

def tape1 : Array Nat := #[0x27e01027a010cf1010449010144202184201f7e201d82201b7c0108a220177320156720133d201165200f29200d79200b31200941200761200571200201]

def tape2 : Array Nat := #[0x11901008201065a01066901009b01057b01055001051101054c0109da010b4f010b110100f3201b2e20191620170e2014f22012ea2010e8200eda200cdb200acf2008d02006d22004d3200201]

def tape3 : Array Nat := #[0x1b10101a901008901036301007101006801020f0101f70101c90100a80103ad01027b01010c20255e202376202152201f3a201d2a201b262019032016f42014f12012e82010e2200ec6200cc9200ace2008cf2006d12004d2200201]

def tape4 : Array Nat := #[0x12301008e01008701038901019d0100f60100a20101db0101d5010b810114170113df20257020235c20217c201f7e201d82201b422019222017122014f22012ea2010da200ed7200cd6200acd2008ce2006d02004d1200201]

def tape5 : Array Nat := #[0x56201020c01039f01019c0101da202b672029740113dc20257720237b20217d201f35201d3d201b412019212017112014f12012e92010d9200ed6200cd5200acc2008cd2006cf2004d0200201]

def tape6 : Array Nat := #[0x3360103330101ad0100a60107a701009c0104b701049b010ad3010291010219010dfd202160201f7c201d6c201b4c20193c2017002014f82012e82010e4200ed6200cd5200acb2008cc2006ce2004cf200201]

def tape7 : Array Nat := #[0x5630104d60103710103590103850106d40101e201011301057a01009d01050c0103af01021220236520215b201f81201d39201b2d2019092016f92014f62012e72010dd200ed7200cd6200ad02008cb2006cd2004ce200201]

def tape8 : Array Nat := #[0x990100840100820100f60101d30101160105630104dd0102130101992029742027840104a520237e20216e201f82201d72201b4a20194220173220150a2012ee2010ea200eda200cd6200ad02008cf2006cc2004cd200201]

def tape9 : Array Nat := #[0x3e601011101010b010096010286010125010f6e01017220235e20214a201f40201d6d201b5901052a2016ff2014fb2012f52010f2200ede200cd9200ad82008d12006d02004cd2002cc]

def tape10 : Array Nat := #[0x3f301021301020b01055f202164201f7c010885201b7620196a2017120103c5201306201102200ee6200cde200ad72008d22006d12004ce0100b9]

lemma cert0 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 0)) = true)
    (hblue : ∀ i : Fin 389, 194 - 0 < i.val → i.val < 194 + 0 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 0], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 0).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 0).testBit x = true
    · have hbnd := (blueInterior_spec 0 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape0 400 0 [194 - 0] (allowed 0) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape0 400 0 [194 - 0] (allowed 0) hr ha hw


lemma cert1 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 1)) = true)
    (hblue : ∀ i : Fin 389, 194 - 1 < i.val → i.val < 194 + 1 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 1], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 1).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 1).testBit x = true
    · have hbnd := (blueInterior_spec 1 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape1 400 0 [194 - 1] (allowed 1) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape1 400 0 [194 - 1] (allowed 1) hr ha hw


lemma cert2 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 2)) = true)
    (hblue : ∀ i : Fin 389, 194 - 2 < i.val → i.val < 194 + 2 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 2], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 2).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 2).testBit x = true
    · have hbnd := (blueInterior_spec 2 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape2 400 0 [194 - 2] (allowed 2) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape2 400 0 [194 - 2] (allowed 2) hr ha hw


lemma cert3 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 3)) = true)
    (hblue : ∀ i : Fin 389, 194 - 3 < i.val → i.val < 194 + 3 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 3], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 3).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 3).testBit x = true
    · have hbnd := (blueInterior_spec 3 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape3 400 0 [194 - 3] (allowed 3) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape3 400 0 [194 - 3] (allowed 3) hr ha hw


lemma cert4 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 4)) = true)
    (hblue : ∀ i : Fin 389, 194 - 4 < i.val → i.val < 194 + 4 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 4], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 4).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 4).testBit x = true
    · have hbnd := (blueInterior_spec 4 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape4 400 0 [194 - 4] (allowed 4) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape4 400 0 [194 - 4] (allowed 4) hr ha hw


lemma cert5 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 5)) = true)
    (hblue : ∀ i : Fin 389, 194 - 5 < i.val → i.val < 194 + 5 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 5], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 5).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 5).testBit x = true
    · have hbnd := (blueInterior_spec 5 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape5 400 0 [194 - 5] (allowed 5) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape5 400 0 [194 - 5] (allowed 5) hr ha hw


lemma cert6 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 6)) = true)
    (hblue : ∀ i : Fin 389, 194 - 6 < i.val → i.val < 194 + 6 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 6], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 6).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 6).testBit x = true
    · have hbnd := (blueInterior_spec 6 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape6 400 0 [194 - 6] (allowed 6) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape6 400 0 [194 - 6] (allowed 6) hr ha hw


lemma cert7 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 7)) = true)
    (hblue : ∀ i : Fin 389, 194 - 7 < i.val → i.val < 194 + 7 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 7], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 7).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 7).testBit x = true
    · have hbnd := (blueInterior_spec 7 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape7 400 0 [194 - 7] (allowed 7) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape7 400 0 [194 - 7] (allowed 7) hr ha hw


lemma cert8 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 8)) = true)
    (hblue : ∀ i : Fin 389, 194 - 8 < i.val → i.val < 194 + 8 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 8], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 8).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 8).testBit x = true
    · have hbnd := (blueInterior_spec 8 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape8 400 0 [194 - 8] (allowed 8) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape8 400 0 [194 - 8] (allowed 8) hr ha hw


lemma cert9 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 9)) = true)
    (hblue : ∀ i : Fin 389, 194 - 9 < i.val → i.val < 194 + 9 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 9], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 9).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 9).testBit x = true
    · have hbnd := (blueInterior_spec 9 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape9 400 0 [194 - 9] (allowed 9) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape9 400 0 [194 - 9] (allowed 9) hr ha hw


lemma cert10 {r : Fin 389 → Bool} (hn : ¬ Mono r)
    (hred : r (Fin.ofNat 389 (194 - 10)) = true)
    (hblue : ∀ i : Fin 389, 194 - 10 < i.val → i.val < 194 + 10 → r i = false) : False := by
  let R : Nat → Prop := fun x => x < 389 ∧ r (Fin.ofNat 389 x) = true
  have hntr : ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False := by
    simpa [R] using noTriple_of_not_mono (r:=r) hn
  have hit : Hits R := by
    simpa [R] using all_hit (r:=r) hn
  have hr : ∀ x ∈ [194 - 10], R x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨by omega, hred⟩
  have ha : ∀ x, R x → (allowed 10).testBit x = true := by
    intro x hx
    by_cases hb : (blueInterior 10).testBit x = true
    · have hbnd := (blueInterior_spec 10 (by omega) x hx.1).mp hb
      have hf0 := hblue ⟨x, hx.1⟩ (by omega) (by omega)
      have heq : Fin.ofNat 389 x = ⟨x, hx.1⟩ := Fin.ext (Nat.mod_eq_of_lt hx.1)
      have hf : r (Fin.ofNat 389 x) = false := by simpa [heq] using hf0
      cases hx.2
      cases hf
    · simp [allowed, Nat.testBit_xor, full_spec x hx.1, hb]
  have hw : walk tape10 400 0 [194 - 10] (allowed 10) = true := by decide +kernel
  exact walk_sound (r:=r) hn hit tape10 400 0 [194 - 10] (allowed 10) hr ha hw


theorem OMA.solution : OMA.R_Green14_W_3_20_R1.H3 := by
  intro r j hjlo hjhi hred hblue
  by_contra hn
  by_cases h0 : j.val = 0
  · have hjEq : j = ⟨0, by decide⟩ := Fin.ext h0
    subst j
    omega
  by_cases h1 : j.val = 1
  · have hjEq : j = ⟨1, by decide⟩ := Fin.ext h1
    subst j
    omega
  by_cases h2 : j.val = 2
  · have hjEq : j = ⟨2, by decide⟩ := Fin.ext h2
    subst j
    omega
  by_cases h3 : j.val = 3
  · have hjEq : j = ⟨3, by decide⟩ := Fin.ext h3
    subst j
    omega
  by_cases h4 : j.val = 4
  · have hjEq : j = ⟨4, by decide⟩ := Fin.ext h4
    subst j
    omega
  by_cases h5 : j.val = 5
  · have hjEq : j = ⟨5, by decide⟩ := Fin.ext h5
    subst j
    omega
  by_cases h6 : j.val = 6
  · have hjEq : j = ⟨6, by decide⟩ := Fin.ext h6
    subst j
    exact cert6 (r:=r) hn (by simpa using hred) (by simpa using hblue)
  by_cases h7 : j.val = 7
  · have hjEq : j = ⟨7, by decide⟩ := Fin.ext h7
    subst j
    exact cert7 (r:=r) hn (by simpa using hred) (by simpa using hblue)
  by_cases h8 : j.val = 8
  · have hjEq : j = ⟨8, by decide⟩ := Fin.ext h8
    subst j
    exact cert8 (r:=r) hn (by simpa using hred) (by simpa using hblue)
  by_cases h9 : j.val = 9
  · have hjEq : j = ⟨9, by decide⟩ := Fin.ext h9
    subst j
    exact cert9 (r:=r) hn (by simpa using hred) (by simpa using hblue)
  by_cases h10 : j.val = 10
  · have hjEq : j = ⟨10, by decide⟩ := Fin.ext h10
    subst j
    exact cert10 (r:=r) hn (by simpa using hred) (by simpa using hblue)
  omega

end OMA.W320Cert
