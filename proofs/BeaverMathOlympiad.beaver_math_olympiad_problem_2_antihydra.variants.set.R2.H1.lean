import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2

/-!
An invariant proof for the antihydra step H1.  The auxiliary bound records how
much room is left in the inequality after a prefix of length m; its transition
depends only on a m modulo 16.
-/

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2.H1 := by
  intro a h0 hstep n _hn
  let bound : ℕ → ℕ := fun r =>
    if r = 0 then 3 else if r = 1 then 4 else if r = 2 then 4 else if r = 3 then 3
    else if r = 4 then 2 else if r = 5 then 4 else if r = 6 then 5 else 5
  have inv : ∀ m : ℕ, m = 0 ∨
      3 * Nat.count (fun i => a i % 4 = 2) m + bound (a m % 8) ≤
        2 * Nat.count (fun i => Even (a i)) m := by
    intro m
    induction m with
    | zero =>
        exact Or.inl rfl
    | succ m ih =>
        rcases ih with hm | ih
        · right
          subst m
          have ha1 : a 1 = 12 := by
            rw [hstep 0, h0]
            norm_num
          norm_num [bound, ha1, h0, Nat.count_succ]
        · right
          obtain ⟨q, r, hr, hx⟩ : ∃ q r : ℕ, r < 16 ∧ a m = 16 * q + r :=
            ⟨a m / 16, a m % 16, Nat.mod_lt _ (by decide), by omega⟩
          have hnext : a (m + 1) = 3 * (16 * q + r) / 2 := by
            rw [hstep, hx]
          rw [hx, hnext] at ih ⊢
          interval_cases r <;>
            simp [bound, Nat.count_succ, Nat.add_mul, mul_add, add_assoc] <;>
            omega
  have h := inv n
  rcases h with hn0 | hineq
  · subst n
    simp
  · omega
