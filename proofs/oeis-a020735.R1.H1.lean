import OMAReductions.R_oeis_a020735_R1

/-! The pronic term fixes the prime summand. Store only its index and check the arithmetic bound before subtraction. -/

private def primeCheck (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p
private instance : DecidablePred primeCheck :=
  fun p => inferInstanceAs (Decidable (2 ≤ p ∧ p.minFac = p))

private theorem prime_of_check {p : ℕ} (h : primeCheck p) : p.Prime :=
  Nat.prime_def_minFac.mpr h

private def witnesses : Array ℕ := #[
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 0,
  1, 0, 1, 4, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0,
  1, 4, 0, 1, 4, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 2, 3, 4,
  3, 0, 1, 0, 1, 7, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 3, 0,
  1, 0, 1, 4, 0, 1, 4, 0, 0, 1, 2, 2, 10, 0, 0, 1, 0, 0, 1, 2,
  2, 7, 3, 0, 1, 6, 2, 4, 5, 0, 1, 0, 0, 1, 0, 1, 7, 0, 0, 1,
  2, 2, 4, 0, 1, 7, 0, 1, 4, 0, 1, 7, 0, 0, 1, 2, 0, 1, 0, 0,
  1, 2, 2, 4, 0, 1, 4, 2, 4, 4, 3, 0, 1, 0, 0, 1, 0, 1, 10, 2,
  3, 4, 3, 0, 1, 6, 0, 1, 5, 2, 13, 0, 0, 1, 0, 1, 4, 0, 1, 7,
  2, 0, 1, 3, 0, 1, 5, 0, 1, 0, 1, 4, 0, 1, 4, 2, 0, 1, 0, 1,
  7, 2, 0, 1, 3, 2, 4, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 0,
  1, 10, 0, 1, 4, 2, 0, 1, 0, 0, 1, 0, 1, 16, 2, 3, 4, 0, 1, 4,
  2, 0, 1, 0, 1, 7, 2, 0, 1, 0, 1, 4, 0, 1, 7, 2, 5, 4, 0, 0,
  1, 2, 2, 10, 3, 3, 19, 5, 0, 1, 6, 0, 1, 5, 2, 7, 0, 1, 4, 0,
  1, 4, 0, 0, 1, 2, 0, 1, 3, 2, 16, 0, 1, 4, 0, 1, 4, 0, 0, 1,
  2, 0, 1, 3, 0, 1, 0, 0, 1, 2, 2, 4, 3, 0, 1, 6, 2, 4, 0, 0,
  1, 0, 1, 4, 0, 1, 7, 0, 0, 1, 2, 2, 7, 3, 0, 1, 0, 1, 4, 0,
  1, 7, 2, 0, 1, 3, 2, 7, 0, 1, 13, 2, 0, 1, 3, 2, 7, 0, 1, 10,
  2, 0, 1, 3, 0, 1, 9, 0, 1, 0, 1, 4, 2, 0, 1, 3, 0, 1, 0, 1,
  7, 2, 0, 1, 0, 1, 4, 2, 3, 7, 3, 0, 1, 5, 2, 7, 0, 1, 10, 2,
  8, 4, 0, 0, 1, 2, 2, 10, 0, 0, 1, 0, 0, 1, 2, 2, 10, 0, 1, 4,
  2, 4, 4, 3, 0, 1, 0, 0, 1, 0, 1, 7, 2, 3, 4, 3, 0, 1, 0, 0,
  1, 0, 1, 13, 2, 3, 4, 3, 4, 4, 6, 0, 1, 0, 1, 7, 2, 0, 1, 3,
  2, 4, 0, 1, 7, 2, 0, 1, 0, 1, 16, 0, 1, 13, 0, 1, 4, 2, 4, 7,
  3, 0, 1, 0, 1, 7, 0, 1, 16, 0, 1, 4, 2, 0, 1, 3, 0, 1, 5, 2]

private def witness (i : ℕ) : ℕ := witnesses[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ i : Fin 500,
    let n := 2 * i.val + 5
    let w := witness i.val
    w ^ 2 + w ≤ n ∧ primeCheck (n - (w ^ 2 + w)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a020735_R1.H1 := by
  intro n hOdd hlo hhi
  let i : Fin 500 := ⟨(n - 5) / 2, by omega⟩
  have he : 2 * i.val + 5 = n := by dsimp [i]; omega
  have h := certificate i
  dsimp only at h
  rw [he] at h
  exact ⟨witness i.val, n - (witness i.val ^ 2 + witness i.val), prime_of_check h.2,
    by omega⟩
