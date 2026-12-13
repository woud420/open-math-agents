import A211384ABCDivisorPower

/-!
# Largest proper divisor and the rounding gap

If a(d) is a prime power, all terms at divisors of d lie in one
divisibility chain. At a paired divisor of a unit step, the gap is
coprime to a(d), so it cannot equal the rounding modulus when d is
composite.
-/

namespace A211384Bridge.Descent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

theorem max_dvd {d : ℕ} (hd : 1<d) :
    d / d.minFac ∈ d.properDivisors ∧
      ∀ e ∈ d.properDivisors, e ≤ d / d.minFac := by
  have hp := (Nat.minFac_prime (show d≠1 by omega)).one_lt
  refine ⟨Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd d), Nat.div_lt_self (by omega) hp⟩,?_⟩
  intro e he
  obtain ⟨hed,hlt⟩ := Nat.mem_properDivisors.mp he
  have he₀ := Nat.pos_of_mem_properDivisors he
  have hq : 2 ≤ d/e := by
    by_contra! h
    have := Nat.mul_div_cancel' hed
    have := Nat.mul_le_mul_left e (show d/e≤1 by omega)
    omega
  exact (Nat.le_div_iff_mul_le (by omega : 0<d.minFac)).mpr
    ((Nat.mul_le_mul_left e (Nat.minFac_le_of_dvd hq (Nat.div_dvd_of_dvd hed))).trans
      (Nat.mul_div_cancel' hed).le)

theorem max_modulus {d r t : ℕ} (hd : 1<d) (hr : r.Prime) (had : a d=r^t) :
    d.properDivisors.lcm a = a (d / d.minFac) := by
  obtain ⟨hm,hle⟩ := max_dvd hd
  refine Nat.dvd_antisymm (Finset.lcm_dvd_iff.mpr ?_) (Finset.dvd_lcm hm)
  intro e he
  have h := increasing.monotone (hle e he)
  have hex (j : ℕ) (hj : j ∈ d.properDivisors) :=
    (Nat.dvd_prime_pow hr).mp (had ▸ term_dvd (Nat.mem_properDivisors.mp hj).1 : a j ∣ r^t)
  obtain ⟨i,_,hi⟩ := hex _ he
  obtain ⟨j,_,hj⟩ := hex _ hm
  rw [hi,hj] at h ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hr.one_lt).mp h)

theorem gap_coprime {n d : ℕ} (hd : 1<d) (hdv : d∣n) (hd' : d-1∣n-1)
    (hu : a n = a (n-1)+1) : Nat.Coprime (gap d) (a d) := by
  have hc : Nat.Coprime (a (n-1)) (a n) := by rw [hu]; simp
  have h := (hc.of_dvd_left (term_dvd hd')).of_dvd_right (term_dvd hdv)
  unfold gap
  exact (Nat.coprime_self_sub_left (increasing.monotone (by omega : d-1≤d))).mpr h

theorem gap_lt_max {n d r t : ℕ} (hd : 2<d) (hdv : d∣n) (hd' : d-1∣n-1)
    (hu : a n = a (n-1)+1) (hr : r.Prime) (had : a d=r^t)
    (hnu : a d ≠ a (d-1)+1) : gap d < a (d / d.minFac) := by
  have he := recurrence d hd
  rw [max_modulus (by omega : 1<d) hr had,add_mul,one_mul] at he
  have hh := Nat.div_mul_le_self (a (d-1)) (a (d / d.minFac))
  have hg := gap_add (d:=d) (by omega)
  apply lt_of_le_of_ne (by omega)
  intro eq
  have hdg : gap d ∣ a d := by
    rw [eq]
    exact term_dvd (Nat.div_dvd_of_dvd (Nat.minFac_dvd d))
  have hc := (gap_coprime (by omega : 1<d) hdv hd' hu).of_dvd_right hdg
  have : gap d=1 := by simpa using hc
  omega

#print axioms gap_lt_max
end A211384Bridge.Descent
