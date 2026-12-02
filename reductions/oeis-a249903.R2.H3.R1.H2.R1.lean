import OMAReductions.R_oeis_a249903_R2_H3_R1

/-!
# A second sieve for the exponent family 30t+12

The base-three repunit must have prime length. Small divisors of the product of the neighbors remove entire classes of t.
The remaining tests are grouped by t modulo 7. The source conjecture
is discussed at https://oeis.org/A249902.
-/

namespace OMA.R_oeis_a249903_R2_H3_R1_H2_R1

/-- The first three residue classes modulo seven after the additional sieve. -/
def H1 : Prop :=
  ∀ t : ℕ, t % 7 < 3 → (t%4 ≠ 1 ∧ t%5 ≠ 1 ∧ t%11 ≠ 10 ∧ t%13 ≠ 3 ∧ t%21 ≠ 14 ∧
      t%22 ≠ 2 ∧ t%23 ≠ 9 ∧ t%26 ≠ 15 ∧ t%28 ≠ 16 ∧ t%88 ≠ 0) → (30*t+13).Prime →
    let x := 3^(30*t+12)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

/-- The remaining residue classes modulo seven after the additional sieve. -/
def H2 : Prop :=
  ∀ t : ℕ, (t % 7 = 3 ∨ t % 7 = 6) →
    (t%4 ≠ 1 ∧ t%5 ≠ 1 ∧ t%11 ≠ 10 ∧ t%13 ≠ 3 ∧ t%21 ≠ 14 ∧
      t%22 ≠ 2 ∧ t%23 ≠ 9 ∧ t%26 ≠ 15 ∧ t%28 ≠ 16 ∧ t%88 ≠ 0) →
    (30*t+13).Prime →
    let x := 3^(30*t+12)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

/-- A proper nontrivial divisor of the length yields a proper nontrivial
divisor of an integral repunit in any base greater than one. -/
theorem repunit_length_prime {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n)
    (hp : ((b^n-1)/(b-1)).Prime) : n.Prime := by
  refine (Nat.prime_def_lt').mpr ⟨hn, ?_⟩
  intro d hd2 hdn hd
  let R (k : ℕ) := (b^k-1)/(b-1)
  have factor (k : ℕ) : (b-1)*R k = b^k-1 := by
    have hs := geom_sum_mul_of_one_le (R := ℕ) (show 1 ≤ b by omega) k
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel ⟨_, by simpa [Nat.mul_comm] using hs.symm⟩
  have dvdR : R d ∣ R n := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < b-1 by omega)
    rw [factor, factor]
    obtain ⟨m, hm⟩ := hd
    rw [hm, pow_mul]
    refine ⟨∑ i ∈ Finset.range m, (b^d)^i, ?_⟩
    rw [Nat.mul_comm]
    have hpos : 0 < b^d := by positivity
    exact (geom_sum_mul_of_one_le (show 1 ≤ b^d by omega) m).symm
  have Rbig : 1 < R d := by
    have hlo := Nat.pow_le_pow_right (show 0 < b by omega) hd2
    have hh := factor d
    have hpos : 0 < b^d := by positivity
    by_contra! hc
    have hz := Nat.mul_le_mul_left (b-1) hc
    rw [mul_one, hh] at hz
    have hle : b^d ≤ b := by omega
    nlinarith
  have Rlt : R d < R n := by
    have hlt : b^d < b^n := Nat.pow_lt_pow_right hb hdn
    have hpos : 0 < b^d := by positivity
    by_contra! hc
    have hz := Nat.mul_le_mul_left (b-1) hc
    rw [factor, factor] at hz
    omega
  have hr : (R n).Prime := hp
  exact (hr.eq_one_or_self_of_dvd _ dvdR).elim (by omega) (by omega)

private theorem product_eq {t : ℕ} :
    (2 * 3^(30*t+12) - 1) * (2 * 3^(30*t+12) + 1) =
      4 * 3^(60*t+24) - 1 := by
  have hpow : 3^(60*t+24) = (3^(30*t+12))^2 := by
    rw [← pow_mul, show (30*t+12)*2 = 60*t+24 by omega]
  rw [hpow]
  let x := 3^(30*t+12)
  change (2*x-1)*(2*x+1)=4*x^2-1
  have hx : 0 < x := by dsimp [x]; positivity
  have identity := congrArg (fun y : ℕ => y * (2*x+1))
    (show (2*x-1)+1=2*x by omega)
  have : (2*x-1)*(2*x+1)+1=4*x^2 := by nlinarith only [identity]
  omega

theorem reject_pair {p m t r : ℕ} (pPrime : p.Prime) (small : p < 531441)
    (period : 3^(60*m) ≡ 1 [MOD p]) (residue : t % m = r)
    (factor : p ∣ 4 * 3^(60*r+24) - 1) :
    ¬ ((2*3^(30*t+12)-1).Prime ∧ (2*3^(30*t+12)+1).Prime) := by
  intro ⟨lower, upper⟩
  have h := OMA.R_oeis_a249903_R2_H3_R1.power_period
    (b := 3^60) (L := m) (M := p) (by rwa [← pow_mul]) t
  rw [residue, ← pow_mul, ← pow_mul] at h
  have hm : 4*3^(60*t+24) ≡ 4*3^(60*r+24) [MOD p] := by
    simpa only [pow_add] using (h.mul_right (3^24)).mul_left 4
  have ht : 1 ≤ 4*3^(60*t+24) := Nat.succ_le_of_lt (by positivity)
  have hr : 1 ≤ 4*3^(60*r+24) := Nat.succ_le_of_lt (by positivity)
  have ht' := Nat.sub_add_cancel ht
  have hr' := Nat.sub_add_cancel hr
  have hsub : 4*3^(60*t+24)-1 ≡ 4*3^(60*r+24)-1 [MOD p] :=
    Nat.ModEq.add_right_cancel' 1 (by simpa only [ht', hr'] using hm)
  have hdvd := Nat.modEq_zero_iff_dvd.mp (hsub.trans (Nat.modEq_zero_iff_dvd.mpr factor))
  rw [← product_eq] at hdvd
  have big : 531441 ≤ 3^(30*t+12) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 12 ≤ 30*t+12)
  rcases pPrime.dvd_mul.mp hdvd with hdvd | hdvd
  · exact (lower.eq_one_or_self_of_dvd p hdvd).elim pPrime.ne_one (by omega)
  · exact (upper.eq_one_or_self_of_dvd p hdvd).elim pPrime.ne_one (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem surviving_residues (t : ℕ)
    (lo : (2*3^(30*t+12)-1).Prime) (hi : (2*3^(30*t+12)+1).Prime) :
    t%4 ≠ 1 ∧ t%5 ≠ 1 ∧ t%7 ≠ 5 ∧ t%11 ≠ 10 ∧ t%13 ≠ 3 ∧
      t%21 ≠ 14 ∧ t%22 ≠ 2 ∧ t%23 ≠ 9 ∧ t%26 ≠ 15 ∧
      t%28 ≠ 16 ∧ t%88 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact reject_pair (p := 17) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 601) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 43) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 23) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 131) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 127) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 89) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 47) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 521) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    exact reject_pair (p := 113) (by decide) (by decide) (by decide) h (by decide) ⟨lo, hi⟩
  · intro h
    have period : 3^(60*88) ≡ 1 [MOD 353] := by
      rw [show 60*88 = 176*30 by decide, pow_mul]
      exact ((show 3^176 ≡ 352 [MOD 353] by decide).pow 30).trans (by decide)
    exact reject_pair (p := 353) (by decide) (by decide) period h (by decide) ⟨lo, hi⟩

set_option maxRecDepth 8192 in
/-- A remaining index under the stated filters can still have a composite neighbor. -/
theorem survivor_with_proper_divisor :
    Nat.Prime 613 ∧ 20%4 ≠ 1 ∧ 20%5 ≠ 1 ∧ 20%7 = 6 ∧ 20%11 ≠ 10 ∧
    20%13 ≠ 3 ∧ 20%21 ≠ 14 ∧ 20%22 ≠ 2 ∧ 20%23 ≠ 9 ∧ 20%26 ≠ 15 ∧
    20%28 ≠ 16 ∧ 20%88 ≠ 0 ∧ 1777 ∣ 2*3^612-1 ∧ 1777 < 2*3^612-1 := by
  decide +kernel

private theorem remaining_family {r : ℕ} (lo : ¬ r < 3) (hi : r < 7)
    (h4 : r ≠ 4) (h5 : r ≠ 5) : r = 3 ∨ r = 6 := by omega

theorem main : H1 → H2 → OMA.R_oeis_a249903_R2_H3_R1.H2 := by
  intro first last t
  change ¬ ((2*3^(30*t+12)-1).Prime ∧ (2*3^(30*t+12)+1).Prime ∧
    ((3*3^(30*t+12)-1)/2).Prime)
  rintro ⟨lo, hi, rep⟩
  have len : (30*t+13).Prime := by
    have hpow : 3^(30*t+13) = 3*3^(30*t+12) := by
      rw [show 30*t+13=30*t+12+1 by omega, pow_succ']
    exact repunit_length_prime (b := 3) (by decide) (by omega) (by rw [hpow]; exact rep)
  obtain ⟨h4, h5, h75, h11, h13, h21, h22, h23, h26, h28, h88⟩ :=
    surviving_residues t lo hi
  have admissible : (t%4 ≠ 1 ∧ t%5 ≠ 1 ∧ t%11 ≠ 10 ∧ t%13 ≠ 3 ∧ t%21 ≠ 14 ∧
      t%22 ≠ 2 ∧ t%23 ≠ 9 ∧ t%26 ≠ 15 ∧ t%28 ≠ 16 ∧ t%88 ≠ 0) :=
    ⟨h4,h5,h11,h13,h21,h22,h23,h26,h28,h88⟩
  have h74 : t%7 ≠ 4 := by
    intro hr
    have hd : 7 ∣ 30*t+13 := by omega
    exact (len.eq_one_or_self_of_dvd 7 hd).elim (by decide) (by omega)
  by_cases h : t%7 < 3
  · exact first t h admissible len ⟨lo,hi,rep⟩
  · have hb := Nat.mod_lt t (by decide : 0 < 7)
    exact last t (remaining_family h hb h74 h75) admissible len ⟨lo,hi,rep⟩

end OMA.R_oeis_a249903_R2_H3_R1_H2_R1
