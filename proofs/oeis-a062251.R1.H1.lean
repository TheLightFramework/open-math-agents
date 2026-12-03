import OMAReductions.R_oeis_a062251_R1

/-! The affine relation determines the first prime from the second. The certificate checks both and rules out truncated subtraction. -/

private def primeCheck (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p
private instance : DecidablePred primeCheck :=
  fun p => inferInstanceAs (Decidable (2 ≤ p ∧ p.minFac = p))

private theorem prime_of_check {p : ℕ} (h : primeCheck p) : p.Prime :=
  Nat.prime_def_minFac.mpr h

private def witnesses : Array ℕ := #[
  2, 2, 3, 2, 3, 2, 5, 2, 5, 2, 3, 3, 7, 2, 3, 2, 3, 2, 5, 2,
  3, 5, 5, 2, 5, 3, 3, 2, 5, 2, 13, 3, 3, 2, 3, 2, 11, 2, 5, 5,
  3, 3, 5, 2, 3, 2, 5, 3, 5, 2, 19, 5, 3, 7, 7, 2, 3, 2, 5, 2,
  7, 11, 3, 2, 5, 2, 5, 3, 11, 5, 3, 5, 13, 5, 5, 2, 3, 2, 7, 2,
  7, 5, 3, 2, 5, 2, 3, 2, 17, 2, 7, 3, 5, 2, 3, 3, 11, 2, 5, 5]

private def witness (i : ℕ) : ℕ := witnesses[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ i : Fin 100,
    let n := i.val + 1
    let w := witness i.val
    0 < n * (w + 1) ∧ primeCheck (n * (w + 1) - 1) ∧ primeCheck w := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a062251_R1.H1 := by
  intro n hhi hlo
  let i : Fin 100 := ⟨n - 1, by omega⟩
  have he : i.val + 1 = n := by dsimp [i]; omega
  have h := certificate i
  dsimp only at h
  rw [he] at h
  exact ⟨n * (witness i.val + 1) - 1, witness i.val, prime_of_check h.2.1,
    prime_of_check h.2.2, by omega⟩
