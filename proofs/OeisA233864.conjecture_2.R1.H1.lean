import OMAReductions.R_OeisA233864_conjecture_2_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.oma233864c2

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => decide (n < d * d) || (decide (n % d ≠ 0) && noDiv n (d + 1) f)

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [noDiv] at h
  | f + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact noDiv_sound n f (d + 1) h2 m hlt hmm hdiv

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n 2 n

lemma primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hmp := Nat.minFac_prime hn1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound n n 2 h n.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd n)

-- For 1 <= n <= 400, k is a verified witness with 2n + sigma(k) prime.
def W : List ℕ := [1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 4, 2, 1, 1, 8, 2, 1, 2, 1, 1, 2, 1, 9, 2, 1, 4, 2, 1, 1, 18, 2, 1, 2, 1, 1, 8, 2, 1, 2, 1, 9, 2, 1, 4, 8, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 9, 8, 9, 4, 8, 2, 1, 2, 1, 4, 2, 1, 1, 18, 4, 4, 2, 1, 1, 8, 2, 1, 8, 2, 1, 2, 1, 9, 2, 1, 4, 2, 1, 1, 8, 4, 4, 2, 1, 1, 2, 1, 1, 18, 16, 4, 32, 2, 1, 8, 8, 4, 8, 2, 1, 2, 1, 1, 2, 1, 4, 2, 1, 1, 8, 4, 16, 2, 1, 16, 2, 1, 9, 2, 1, 4, 2, 1, 1, 18, 2, 1, 2, 1, 1, 32, 4, 36, 2, 1, 9, 8, 8, 4, 8, 2, 1, 2, 1, 1, 2, 1, 9, 18, 8, 4, 32, 2, 1, 8, 2, 1, 8, 4, 4, 2, 1, 1, 2, 1, 9, 2, 1, 4, 18, 2, 1, 8, 2, 1, 8, 2, 1, 2, 1, 9, 2, 1, 4, 18, 2, 1, 2, 1, 4, 8, 2, 1, 18, 4, 4, 2, 1, 1, 18, 4, 4, 2, 1, 1, 8, 2, 1, 2, 1, 9, 2, 1, 4, 8, 2, 1, 2, 1, 1, 2, 1, 16, 18, 4, 9, 2, 1, 4, 18, 2, 1, 2, 1, 4, 8, 2, 1, 2, 1, 64, 2, 1, 9, 49, 4, 4, 2, 1, 1, 18, 8, 9, 18, 8, 4, 32, 2, 1, 8, 2, 1, 8, 4, 36, 2, 1, 9, 2, 1, 4, 2, 1, 1, 8, 2, 1, 8, 4, 16, 2, 1, 9, 2, 1, 4, 2, 1, 1, 8, 2, 1, 18, 2, 1, 2, 1, 1, 18, 16, 4, 8, 2, 1, 8, 4, 4, 2, 1, 1, 2, 1, 9, 2, 1, 4, 2, 1, 1, 8, 9, 4, 8, 2, 1, 2, 1, 9, 2, 1, 4, 8, 2, 1, 72, 4, 9, 2, 1, 4, 8, 2, 1, 32, 4, 9, 2, 1, 4, 18, 2, 1, 8, 2, 1, 18, 2, 1, 2, 1, 4, 8, 2, 1, 49, 2, 1, 2, 1, 4, 32, 2, 1, 2, 1, 9, 32, 16, 4, 8, 2, 1, 18, 4, 16, 2, 1, 9, 18]

def ok (n : ℕ) : Bool :=
  let k := W.getD (n - 1) 0
  decide (0 < k) && decide (k < 2 * n) && primeB (2 * n + σ 1 k)

theorem allOk : (List.range' 1 400).all ok = true := by
  decide +kernel

theorem h1 : ∀ n : ℕ, 0 < n → n ≤ 400 →
    ∃ k, 0 < k ∧ k < 2 * n ∧ Nat.Prime (2 * n + σ 1 k) := by
  intro n hn hn2
  have hmem : n ∈ List.range' 1 400 := by
    rw [List.mem_range'_1]
    omega
  have hok := List.all_eq_true.mp allOk n hmem
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨W.getD (n - 1) 0, hok.1, hok.2.1, primeB_sound hok.2.2⟩

end OMA.oma233864c2

theorem OMA.solution : OMA.R_OeisA233864_conjecture_2_R1.H1 := OMA.oma233864c2.h1
