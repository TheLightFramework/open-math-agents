import OMAReductions.R_oeis_a094960_R1

/-! The witness is a prime base where the sum of the two least significant digits is at least the base. -/

private def primeCheck (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p
private instance : DecidablePred primeCheck :=
  fun p => inferInstanceAs (Decidable (2 ≤ p ∧ p.minFac = p))

private theorem prime_of_check {p : ℕ} (h : primeCheck p) : p.Prime :=
  Nat.prime_def_minFac.mpr h

private def witnesses : Array ℕ := #[
  3, 3, 7, 7, 7, 5, 11, 3, 7, 3, 3, 7, 11, 5, 5, 5, 3, 5, 3, 3,
  5, 13, 11, 11, 11, 3, 11, 3, 3, 11, 5, 13, 7, 11, 3, 5, 3, 3, 5, 5,
  5, 11, 5, 3, 5, 3, 3, 13, 13, 13, 7, 7, 3, 7, 3, 3, 7, 7, 7, 5,
  5, 3, 7, 3, 3, 5, 7, 5, 5, 5, 3, 13, 3, 3, 11, 13, 13, 23, 13, 3,
  5, 3, 3, 11, 5, 5, 13, 7, 3, 5, 3, 3, 5, 5, 5, 5, 11, 3, 17, 3,
  3, 7, 7, 11, 11, 5, 3, 7, 3, 3, 5, 7, 7, 5, 5, 3, 7, 3, 3, 5,
  5, 17, 17, 11, 3, 11, 3, 3, 11, 11, 5, 17, 17, 3, 5, 3, 3, 7, 5, 5,
  5, 13, 3, 5, 3, 3, 11, 11, 7, 7, 7, 3, 13, 3, 3, 5, 7, 7, 7, 5,
  3, 7, 3, 3, 5, 5, 13, 5, 5, 3, 5, 3, 3, 17, 17, 13, 13, 13, 3, 7,
  3, 3, 17, 17, 5, 5, 7, 3, 5, 3, 3, 7, 5, 5, 5, 5, 3, 7, 3, 3,
  7, 13, 13, 7, 7, 3, 7, 3, 3, 5, 5, 7, 7, 5, 3, 5, 3, 3, 5, 5,
  5, 19, 19, 3, 11, 3, 3, 11, 7, 13, 5, 13, 3, 19, 3, 3, 11, 11, 5, 5,
  5, 3, 5, 3, 3, 5, 7, 7, 7, 7, 3, 13, 3, 3, 7, 5, 7, 11, 7, 3,
  5, 3, 3, 5, 5, 5, 11, 5, 3, 5, 3, 3, 11, 19, 11, 11, 11, 3, 11, 3,
  3, 11, 11, 7, 5, 5, 3, 23, 3, 3, 5, 7, 5, 5, 5, 3, 7, 3, 3, 23,
  23, 7, 7, 7, 3, 5, 3, 3, 7, 5, 5, 7, 7, 3, 5, 3, 3, 5, 5, 5,
  5, 13, 3, 13, 3, 3, 7, 11, 17, 23, 5, 3, 7, 3, 3, 5, 11, 11, 5, 5,
  3, 17, 3, 3, 5, 5, 7, 7, 11, 3, 7, 3, 3, 7, 7, 5, 7, 7, 3, 5,
  3, 3, 13, 5, 5, 5, 11, 3, 5, 3, 3, 11, 13, 13, 13, 7, 3, 11, 3, 3,
  5, 7, 7, 13, 5, 3, 11, 3, 3, 5, 5, 11, 5, 5, 3, 5, 3, 3, 11, 7,
  7, 7, 7, 3, 11, 3, 3, 7, 7, 5, 5, 13, 3, 5, 3, 3, 13, 5, 5, 5,
  5, 3]

private def witness (i : ℕ) : ℕ := witnesses[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ i : Fin 422,
    let n := i.val + 79
    let w := witness i.val
    primeCheck w ∧ 3 ≤ w ∧ w ≤ n % w + (n / w) % w := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a094960_R1.H1 := by
  intro n hlo hhi
  let i : Fin 422 := ⟨n - 79, by omega⟩
  have he : i.val + 79 = n := by dsimp [i]; omega
  have h := certificate i
  dsimp only at h
  rw [he] at h
  exact ⟨witness i.val, prime_of_check h.1, h.2.1, h.2.2⟩
