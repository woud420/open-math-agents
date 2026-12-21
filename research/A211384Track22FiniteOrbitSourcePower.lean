import A211384Track22FiniteOrbitSourceMany

/-!
# Finding the prime in the surviving support at each step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_source_power (hq : IsPrime q) (hz : 0<z)
    (hx : 0<x) (hy : 0<y) (hd : y∣z)
    (ht : 0<t) (hb : 0<b)
    (he : t*b^(z.log2+2)<residual (cofaceFree q z y) (cofaceFree q z x)) :
    ∃ u, u∈(residual (Q q z) t).primeFactors ∧
    ∃ d,0<d ∧ d∣y ∧ ¬d∣x ∧ let k := b.factorization u+1; 0<k ∧ ¬u^k∣b ∧ u^k∣multiplier (q*d) ∧
      u^k∣residual (cofaceFree q z d) (cofaceFree q z x) := by
  have hp := Nat.zero_lt_of_lt hq.large
  have hq' := q_pos hp hz
  have hv := coface_free_pos (z:=z) hp hy
  have hu := coface_free_pos (z:=z) hp hx
  have hc := Nat.pos_of_dvd_of_pos (residual_dvd _ (cofaceFree q z x)) hv
  have hh : ¬residual (cofaceFree q z y) (cofaceFree q z x)∣t*b^(z.log2+2) :=
    fun h=>Nat.not_le_of_gt he (Nat.le_of_dvd (Nat.mul_pos ht (Nat.pow_pos hb)) h)
  rw [←Nat.factorization_prime_le_iff_dvd hc.ne'
    (Nat.mul_pos ht (Nat.pow_pos hb)).ne'] at hh
  push Not at hh
  obtain ⟨u,hu',hl⟩ := hh
  rw [origin_value_mul ht (Nat.pow_pos hb),joint_value_pow] at hl
  have h₀ := joint_value_dvd hc hq' (Nat.dvd_trans (residual_dvd ..)
    (coface_free_dvd hp hz hd)) u
  have h₁ := Nat.pos_of_dvd_of_pos (residual_dvd _ t) hq'
  have h₂ : 0<(residual (Q q z) t).factorization u := by
    rw [joint_value_residual hq' ht];omega
  have h₃ : u∈(residual (Q q z) t).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hu',(by simpa using (hu'.pow_dvd_iff_le_factorization h₁.ne').mpr h₂),h₁.ne'⟩
  have h₄ : (y.log2+2)*b.factorization u<(residual (cofaceFree q z y)
      (cofaceFree q z x)).factorization u := by
    have h₅ : y.log2≤z.log2 := by
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.le_of_dvd hz hd)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show y.log2+2≤z.log2+2 by omega)) (by omega)
  let l := (a z).factorization u+(cofaceFree q z x).factorization u
  have hk : (a y).factorization u≤l+b.factorization u :=
    le_trans (joint_value_dvd (positive hy) (positive hz) (divides hd) u)
      (by unfold l;omega)
  have ha : l+b.factorization u+(y.log2+1)*b.factorization u<(a (q*y)).factorization u := by
    rw [joint_value_residual hv hu,cofaceFree,
      joint_value_residual (positive (Nat.mul_pos hp hy)) (positive hz)] at h₄
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.add_mul,Nat.two_mul] at h₄
    unfold l
    omega
  obtain ⟨d,hd',hd₀,h₆,h₇⟩ := origin_raised_supply hq hy u _ _ hk ha
  have h₈ := Nat.mul_pos hp hd'
  refine ⟨u,h₃,d,hd',hd₀,?_,Nat.succ_pos _,
    by rw [hu'.pow_dvd_iff_le_factorization hb.ne'];omega,
    (hu'.pow_dvd_iff_le_factorization (mul_pos_of_step h₈).ne').mpr h₇,?_⟩
  · intro h'
    have h₅ := joint_value_dvd (positive h₈) (positive (Nat.mul_pos hp hx))
      (divides (Nat.mul_dvd_mul_left q h')) u
    unfold l cofaceFree at h₆
    rw [joint_value_residual (positive (Nat.mul_pos hp hx)) (positive hz)] at h₆
    omega
  have h₅ := coface_free_pos (z:=z) hp hd'
  rw [hu'.pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos (residual_dvd ..) h₅).ne',
    joint_value_residual h₅ hu,cofaceFree,joint_value_residual (positive h₈) (positive hz)]
  unfold l at h₆
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_source_power
