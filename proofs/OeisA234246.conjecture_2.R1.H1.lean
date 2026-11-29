import OMAReductions.R_OeisA234246_conjecture_2_R1

set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_2_R1.H1 := by
  intro n hn
  simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- CI rerun trigger (comment only; proof length unchanged).
