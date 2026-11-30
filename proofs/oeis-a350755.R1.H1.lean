import OMAReductions.R_oeis_a350755_R1

theorem OMA.solution : OMA.R_oeis_a350755_R1.H1 := by
  intro m p s k hm hp2 hp3 hp h9 h9s hk hpow hlin
  have hm1 : 1 ≤ m := Nat.Prime.one_le hm
  have hk_le_p : k ≤ p := by
    nlinarith [hp.two_le, h9s]
  have hp_lt : p < 10 ^ m := by
    nlinarith [hp.two_le, h9s, hpow]
  have hsplit : ∃ q r : ℕ, r < 10 ^ m ∧ p = q + r ∧ p ^ 2 = q * 10 ^ m + r := by
    refine ⟨k, p - k, ?_, ?_, ?_⟩
    · omega
    · omega
    · have hcancel : p - k + k = p := Nat.sub_add_cancel hk_le_p
      nlinarith
  exact (Kaprekar.no_three hp hm1 hsplit) hp3
