import OMAReductions.R_oeis_a072341_R1

/-! The recorded multiplier is checked against the exact upstream sum of divisors. -/

open OMA.S_oeis_a072341

private def primeCheck (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p
private instance : DecidablePred primeCheck :=
  fun p => inferInstanceAs (Decidable (2 ≤ p ∧ p.minFac = p))

private theorem prime_of_check {p : ℕ} (h : primeCheck p) : p.Prime :=
  Nat.prime_def_minFac.mpr h

private def witnesses : Array ℕ := #[
  1, 2, 1, 4, 1, 1, 2, 2, 4, 1, 1, 1, 2, 3, 3, 10, 1, 2, 2, 1,
  3, 1, 3, 1, 10, 1, 1, 2, 1, 1, 3, 2, 2, 2, 2, 6, 5, 1, 2, 2,
  1, 1, 2, 4, 1, 1, 2, 3, 4, 4, 1, 2, 2, 2, 1, 2, 3, 2, 1, 2]

private def witness (i : ℕ) : ℕ := witnesses[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ i : Fin 60,
    let n := i.val + 1
    let w := witness i.val
    w ≤ n ∧ primeCheck (w * sigma n + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := by
  intro n hhi hlo
  let i : Fin 60 := ⟨n - 1, by omega⟩
  have he : i.val + 1 = n := by dsimp [i]; omega
  have h := certificate i
  dsimp only at h
  rw [he] at h
  exact ⟨witness i.val, h.1, prime_of_check h.2⟩
