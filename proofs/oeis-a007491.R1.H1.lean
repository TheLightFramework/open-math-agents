import OMAReductions.R_oeis_a007491_R1

/-! For each square interval, one prime witness is enough. The kernel checks both strict endpoints and primality. -/

private def primeCheck (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p
private instance : DecidablePred primeCheck :=
  fun p => inferInstanceAs (Decidable (2 ≤ p ∧ p.minFac = p))

private theorem prime_of_check {p : ℕ} (h : primeCheck p) : p.Prime :=
  Nat.prime_def_minFac.mpr h

private def witnesses : Array ℕ := #[
  2, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257, 293, 331, 367, 401,
  443, 487, 541, 577, 631, 677, 733, 787, 853, 907, 967, 1031, 1091, 1163, 1229, 1297, 1373, 1447, 1523, 1601,
  1693, 1777, 1861, 1949, 2027, 2129, 2213, 2309, 2411, 2503, 2609, 2707, 2819, 2917, 3037, 3137, 3251, 3371, 3491, 3607,
  3727, 3847, 3989, 4099, 4229, 4357, 4493, 4637, 4783, 4903, 5051, 5189, 5333, 5477, 5639, 5779, 5939, 6089, 6247, 6421,
  6563, 6733, 6899, 7057, 7229, 7411, 7573, 7753, 7927, 8101, 8287, 8467, 8663, 8837, 9029, 9221, 9413, 9613, 9803, 10007]

private def witness (i : ℕ) : ℕ := witnesses[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ i : Fin 100,
    let n := i.val + 1
    let w := witness i.val
    n ^ 2 < w ∧ w < (n + 1) ^ 2 ∧ primeCheck w := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a007491_R1.H1 := by
  intro n hn hpos
  let i : Fin 100 := ⟨n - 1, by omega⟩
  have he : i.val + 1 = n := by dsimp [i]; omega
  have h := certificate i
  dsimp only at h
  rw [he] at h
  exact ⟨witness i.val, h.1, h.2.1, prime_of_check h.2.2⟩
