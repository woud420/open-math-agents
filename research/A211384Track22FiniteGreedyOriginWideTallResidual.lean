import A211384Track22FiniteGreedyOriginWideTallResult

/-!
# Each grouped deletion carries a large residual of the upper quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem OriginBundles.tall_gain (o : OriginBundles p z k K)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hp : 3375≤p) (ha : 24*(i*i)≤p) (hk : 5≤k)
    (hi : 0< i) (hr : r∈K) :
    a (z-1)^i*a (p*z)<a (p*p*z/r) := by
  have hz' := o.fraction hp (by omega : 0<z) hk
  obtain ⟨hv,hl,he,_⟩ := o.admissible _ hr
  have hg : a z^i*a (p*z)≤a (z-1)^i*a (p*p*z/r) := by
    rw [Nat.mul_div_assoc _ he]
    have h₁ := Nat.mul_div_cancel' he
    have h₂ : Peak p p (r*(z/r)) := by rwa [h₁]
    simpa only [h₁] using h₂.origin_bridge_even (by rwa [h₁]) hv hi ha hl
  have hy := positive (by omega : 0<z-1)
  have h₁ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
  have h₂ : a (z-1)^2<a z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact lt_of_lt_of_le h₁ (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  apply Nat.lt_of_mul_lt_mul_left (a:=a (z-1)^i)
  rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h₂ hi.ne')
    (positive (by positivity))) hg

theorem origin_tall_residual (hp : 0<p) (hz : 0<z) (hd : d∣p*p*z) (hd' : 0<d) :
    residual (a d) (c*a (p*z))∣residual (Q p (p*z)) c := by
  have hu := (residual_spec (q_pos hp (Nat.mul_pos hp hz))).mp
    (Nat.dvd_refl (residual (Q p (p*z)) c))
  have hv := Nat.mul_dvd_mul_right hu (a (p*z))
  rw [quot,←Nat.mul_assoc p p,Nat.mul_assoc _ c] at hv
  exact (residual_spec (positive hd')).mpr (dvd_trans (divides hd) hv)

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.tall_gain
#print axioms A211384Rounding.origin_tall_residual
