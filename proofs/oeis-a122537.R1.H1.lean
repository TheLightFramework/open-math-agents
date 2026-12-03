import OMAReductions.R_oeis_a122537_R1

open OMA.S_oeis_a122537

/-! Certify every step of the initial greedy construction by membership and minimality.
The recorded values are then used for the divisibility test. -/

private def entry (k : ℕ) : ℕ :=
  (#[1, 4, 6, 16, 25, 30, 35, 40, 45, 100, 110, 120, 143, 154, 180,
    192, 204, 216, 228, 260] : Array ℕ)[k]?.getD 0

private def replay : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => entry (k + 1) :: replay k

private def admissible (n m : ℕ) (l : List ℕ) : Prop :=
  l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y

private instance (n m : ℕ) (l : List ℕ) : Decidable (admissible n m l) := by
  unfold admissible
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem greedyChecks : ∀ i : Fin 19,
    admissible (i.val + 2) (entry (i.val + 1)) (replay i.val) ∧
    ∀ m : Fin (entry (i.val + 1)), ¬ admissible (i.val + 2) m.val (replay i.val) := by
  decide +kernel

private theorem next_eq (k : ℕ) (hk : k < 19) :
    next (k + 2) (replay k) = entry (k + 1) := by
  have h := greedyChecks ⟨k, hk⟩
  unfold next
  apply IsLeast.csInf_eq
  refine ⟨h.1, ?_⟩
  intro m hm
  by_contra! hsmall
  exact h.2 ⟨m, hsmall⟩ hm

private theorem terms_eq (k : ℕ) (hk : k ≤ 19) : terms k = replay k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change next (k + 2) (terms k) :: terms k = entry (k + 1) :: replay k
    rw [ih (by omega), next_eq k (by omega)]

private theorem head_eq (k : ℕ) : (replay k).headD 0 = entry k := by
  cases k <;> rfl

private theorem dividesChecked : ∀ i : Fin 20,
    (i.val + 1) ^ 2 ∣ entry i.val ↔ i.val + 1 ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a122537_R1.H1 := by
  intro n hn hb
  rw [a, terms_eq (n - 1) (by omega), head_eq]
  let i : Fin 20 := ⟨n - 1, by omega⟩
  have h := dividesChecked i
  have hn' : i.val + 1 = n := by dsimp [i]; omega
  rw [hn'] at h
  exact h
