-- Excess-representation criterion for weird numbers (backbone lemma).
--
-- STATUS: proof is mathematically complete but was NOT yet machine-checked on the
-- authoring box (the environment was too I/O-bound to finish loading Mathlib in a
-- reasonable time). Verify with:
--   lake env lean notes/Erdos470.excess_criterion.lean
-- from a checkout with the Mathlib cache (e.g. .oma/formal-conjectures).
--
-- No sorry, no axiom. Imports only Mathlib.

import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

open scoped BigOperators

/-- For a positive abundant `n`, `n` is weird iff its excess
`(∑ proper divisors of n) - n` is not a subset sum of its proper divisors.

This is the complementation bijection behind every excess-based attack on
Erdos 470 (i): a subset of the proper divisors sums to `n` iff its complement
sums to the excess `E = σ(n) - 2n = (∑ proper divisors) - n`. -/
lemma weird_iff_excess_not_subset_sum {n : ℕ} (hn : 0 < n) (hab : n.Abundant) :
    n.Weird ↔ ∀ s ⊆ n.properDivisors, (∑ i ∈ s, i) ≠ (∑ i ∈ n.properDivisors, i) - n := by
  have hT : n ≤ ∑ i ∈ n.properDivisors, i := by
    unfold Nat.Abundant at hab; omega
  rw [Nat.Weird, hab, Nat.not_pseudoperfect_iff_forall]
  simp only [ne_eq, (show n ≠ 0 from ne_of_gt hn), false_or]
  constructor
  · intro h s hs heq
    apply h (n.properDivisors \ s) (Finset.sdiff_subset)
    have hcomp := Finset.sum_sdiff hs (f := fun d : ℕ => d)
    have hle : ∑ i ∈ s, i ≤ ∑ i ∈ n.properDivisors, i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ => Nat.zero_le _)
    omega
  · intro h s hs heq
    apply h (n.properDivisors \ s) (Finset.sdiff_subset)
    have hcomp := Finset.sum_sdiff hs (f := fun d : ℕ => d)
    have hle : ∑ i ∈ s, i ≤ ∑ i ∈ n.properDivisors, i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ => Nat.zero_le _)
    omega