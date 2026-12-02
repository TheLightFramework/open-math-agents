import OMAReductions.R_oeis_a249903_R2_H3_R1

/-!
# A second sieve for the exponent family 30t+12

The base-three repunit must have prime length. Small fixed divisors
also remove entire classes of t from the neighboring prime candidates.
The remaining tests are grouped by t modulo 7. The source conjecture
is discussed at https://oeis.org/A249902.
-/

namespace OMA.R_oeis_a249903_R2_H3_R1_H2_R1

/-- The first three residue classes modulo seven after the additional sieve. -/
def H1 : Prop :=
  ∀ t : ℕ, t % 7 < 3 → t % 5 ≠ 1 → t % 8 ≠ 1 → t % 8 ≠ 5 →
    t % 176 ≠ 0 → (30*t+13).Prime →
    let x := 3^(30*t+12)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

/-- The remaining residue classes modulo seven after the additional sieve. -/
def H2 : Prop :=
  ∀ t : ℕ, (t % 7 = 3 ∨ t % 7 = 6) → t % 5 ≠ 1 → t % 8 ≠ 1 →
    t % 8 ≠ 5 → t % 176 ≠ 0 → (30*t+13).Prime →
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

/-- Reduce the shared exponential input at a known period before taking
either endpoint. Both endpoints retain the same exponent. -/
private theorem endpoint_mod {m p t r : ℕ} (period : 3^(30*m) ≡ 1 [MOD p])
    (residue : t%m=r) :
    3^(30*t+12) ≡ 3^(30*r+12) [MOD p] := by
  have h := OMA.R_oeis_a249903_R2_H3_R1.power_period
    (b := 3^30) (L := m) (M := p) (by rwa [← pow_mul]) t
  rw [residue, ← pow_mul, ← pow_mul] at h
  simpa only [pow_add] using h.mul_right (3^12)

private theorem reject_upper {p m t r : ℕ} (period : 3^(30*m) ≡ 1 [MOD p])
    (residue : t%m=r) (hd : p ∣ 2*3^(30*r+12)+1) (hp : 1 < p)
    (hlt : p < 2*3^(30*t+12)+1) : ¬ (2*3^(30*t+12)+1).Prime := by
  intro prime
  have h := ((endpoint_mod period residue).mul_left 2).add_right 1
  have dvd := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (prime.eq_one_or_self_of_dvd p dvd).elim (by omega) (by omega)

private theorem reject_lower {p m t r : ℕ} (period : 3^(30*m) ≡ 1 [MOD p])
    (residue : t%m=r) (hd : p ∣ 2*3^(30*r+12)-1) (hp : 1 < p)
    (hlt : p < 2*3^(30*t+12)-1) : ¬ (2*3^(30*t+12)-1).Prime := by
  intro prime
  have ha : 0 < 3^(30*t+12) := by positivity
  have hb : 0 < 3^(30*r+12) := by positivity
  have h : 2*3^(30*t+12)-1 ≡ 2*3^(30*r+12)-1 [MOD p] :=
    Nat.ModEq.add_right_cancel' 1 (by
      simpa only [show 2*3^(30*t+12)-1+1=2*3^(30*t+12) by omega,
        show 2*3^(30*r+12)-1+1=2*3^(30*r+12) by omega]
        using (endpoint_mod period residue).mul_left 2)
  have dvd := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (prime.eq_one_or_self_of_dvd p dvd).elim (by omega) (by omega)

/-- Necessary conditions on one shared index for all three prime tests. -/
theorem survivors (t : ℕ) (lo : (2*3^(30*t+12)-1).Prime)
    (hi : (2*3^(30*t+12)+1).Prime) (rep : ((3*3^(30*t+12)-1)/2).Prime) :
    (30*t+13).Prime ∧ t%5 ≠ 1 ∧ t%8 ≠ 1 ∧ t%8 ≠ 5 ∧ t%176 ≠ 0 ∧
      t%7 ≠ 4 ∧ t%7 ≠ 5 := by
  have big : 531441 ≤ 3^(30*t+12) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 12 ≤ 30*t+12)
  have len : (30*t+13).Prime := by
    have hpow : 3^(30*t+13) = 3*3^(30*t+12) := by
      rw [show 30*t+13=30*t+12+1 by omega, pow_succ']
    exact repunit_length_prime (b := 3) (by decide) (by omega) (by rw [hpow]; exact rep)
  refine ⟨len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact reject_lower (p := 601) (m := 5) (by decide) h (by decide) (by decide) (by omega) lo
  · intro h
    exact reject_upper (p := 17) (m := 8) (by decide) h (by decide) (by decide) (by omega) hi
  · intro h
    exact reject_lower (p := 17) (m := 8) (by decide) h (by decide) (by decide) (by omega) lo
  · intro h
    have period : 3^(30*176) ≡ 1 [MOD 353] := by
      rw [Nat.mul_comm 30 176, pow_mul]
      exact ((show 3^176 ≡ 352 [MOD 353] by decide).pow 30).trans (by decide)
    exact reject_upper period h (by decide) (by decide) (by omega) hi
  · intro h
    have hd : 7 ∣ 30*t+13 := by omega
    exact (len.eq_one_or_self_of_dvd 7 hd).elim (by decide) (by omega)
  · intro h
    exact reject_upper (p := 43) (m := 7) (by decide) h (by decide) (by decide) (by omega) hi

/-- At t=2 every sieve condition passes, yet a different proper divisor
rules out the lower candidate. This records the limit of the sieve. -/
theorem survivor_with_proper_divisor :
    Nat.Prime 73 ∧ 2%5 ≠ 1 ∧ 2%8 ≠ 1 ∧ 2%8 ≠ 5 ∧ 2%176 ≠ 0 ∧
      2%7 ≠ 4 ∧ 2%7 ≠ 5 ∧ 89 ∣ 2*3^72-1 ∧ 89 < 2*3^72-1 := by decide

theorem main : H1 → H2 → OMA.R_oeis_a249903_R2_H3_R1.H2 := by
  intro first last t
  change ¬ ((2*3^(30*t+12)-1).Prime ∧ (2*3^(30*t+12)+1).Prime ∧
    ((3*3^(30*t+12)-1)/2).Prime)
  rintro ⟨lo, hi, rep⟩
  obtain ⟨len, h5, h81, h85, h176, h74, h75⟩ := survivors t lo hi rep
  by_cases h : t%7 < 3
  · exact first t h h5 h81 h85 h176 len ⟨lo,hi,rep⟩
  · have hb := Nat.mod_lt t (by decide : 0 < 7)
    exact last t (by omega) h5 h81 h85 h176 len ⟨lo,hi,rep⟩

end OMA.R_oeis_a249903_R2_H3_R1_H2_R1
