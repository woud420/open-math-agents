import A211384Track22FiniteOrbitFinalDouble
import A211384Track22OrbitSourceDepth
import A211384Track22FiniteGreedyOriginRaisedSupply

/-!
# Tracing an exclusive prime power to a specific earlier multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_source_exclusive (hq : IsPrime q) (hz : 0<z)
    (hx : 0<x) (hd : x∣z) (hy : 0<y)
    (hu : Nat.Prime u) (hj : 0<j)
    (he : u^j∣residual (cofaceFree q z x) (cofaceFree q z y))
    (hl : a (z-1)<u^j) :
    ∃ d k,0<d ∧ d∣x ∧ ¬d∣y ∧ 0<k ∧ a (z-1)<(u^k)^(z.log2+2) ∧
      u^k∣multiplier (q*d) ∧ u^k∣residual (cofaceFree q z d) (cofaceFree q z y) := by
  have hp := Nat.zero_lt_of_lt hq.large
  have hp' := coface_free_pos (z:=z) hp hx
  have hq' := coface_free_pos (z:=z) hp hy
  have ht := Nat.pos_of_dvd_of_pos (residual_dvd _ (cofaceFree q z y)) hp'
  have hh := (hu.pow_dvd_iff_le_factorization ht.ne').mp he
  rw [joint_value_residual hp' hq',cofaceFree,
    joint_value_residual (positive (Nat.mul_pos hp hx)) (positive hz)] at hh
  obtain ⟨m,hm,hj'⟩ := orbit_source_depth hj x
  let l := (a z).factorization u+(cofaceFree q z y).factorization u
  have hk : (a x).factorization u≤l+m :=
    le_trans (joint_value_dvd (positive hx) (positive hz) (divides hd) u)
      (by unfold l;omega)
  have ha : l+m+(x.log2+1)*m<(a (q*x)).factorization u := by
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.add_mul,Nat.two_mul] at hm
    unfold l
    omega
  obtain ⟨d,hd',hd₀,h₁,h₂⟩ := origin_raised_supply hq hx u _ _ hk ha
  have h₃ := Nat.mul_pos hp hd'
  have h₄ : x.log2≤z.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.le_of_dvd hz hd)
  refine ⟨d,m+1,hd',hd₀,?_,Nat.succ_pos _,orbit_source_limit hu.pos hj h₄ hl hj',
    (hu.pow_dvd_iff_le_factorization (mul_pos_of_step h₃).ne').mpr h₂,?_⟩
  · intro h'
    have h₅ := joint_value_dvd (positive h₃) (positive (Nat.mul_pos hp hy))
      (divides (Nat.mul_dvd_mul_left q h')) u
    unfold l cofaceFree at h₁
    rw [joint_value_residual (positive (Nat.mul_pos hp hy)) (positive hz)] at h₁
    omega
  have h₅ := coface_free_pos (z:=z) hp hd'
  rw [hu.pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos (residual_dvd ..) h₅).ne',
    joint_value_residual h₅ hq',cofaceFree,joint_value_residual (positive h₃) (positive hz)]
  unfold l at h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_source_exclusive
