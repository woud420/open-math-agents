import A211384Track22FiniteGreedyOriginAnchor

/-!
# Separating the chosen term in both divisibility and prime valuation from every other selected row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginAnchor.outside (h : OriginAnchor p q z d i b t w u v)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hb : 0<b)
    (hj : CornerIndex z j) (hd : originFoot p q z j∣d) :
    ¬u∣j := by
  intro hx
  obtain ⟨_,_,hw,he,_,ht,h₁,h₂⟩ := h
  have hh := origin_raw_foot hp hq hz hj.1 h₁.1 h₂.1 ⟨hx,fun hw=>by rwa [←he hw]⟩
  have hv := Nat.pos_of_dvd_of_pos hh (origin_foot_pos hp hq hz hj.1)
  rw [rise_unit hv (Nat.dvd_trans hh hd)] at ht
  have := Nat.eq_one_of_dvd_one ht
  omega

theorem origin_compared (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hh : residual (y*z) b∣d) :
    residual (residual (x*z) b) d∣residual x y := by
  have hv := (residual_spec (Nat.mul_pos hy hz)).mp hh
  have hu := Nat.mul_dvd_mul_right ((residual_spec hx (v:=y)).mp (Nat.dvd_refl _)) z
  apply (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hx hz))).mpr
  apply (residual_spec (Nat.mul_pos hx hz)).mpr
  rw [Nat.mul_assoc] at hu ⊢
  exact Nat.dvd_trans hu (Nat.mul_dvd_mul_left _ hv)

theorem origin_compared_square (hx : 0<x) (hy : 0<y) (hh : residual (y*y) b∣d) :
    residual (residual (x*x) b) d∣(residual x y)^2 := by
  have hv := (residual_spec (Nat.mul_pos hy hy)).mp hh
  have hu := (residual_spec hx (v:=y)).mp (Nat.dvd_refl _)
  apply (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hx hx))).mpr
  apply (residual_spec (Nat.mul_pos hx hx)).mpr
  rw [Nat.pow_two,Nat.mul_assoc]
  apply Nat.dvd_trans (Nat.mul_dvd_mul hu hu)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_dvd_mul_left _ hv

theorem OriginAnchor.opposed (h : OriginAnchor p q z d i b t w u v)
    (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hj : CornerIndex z j) (hd : originFoot p q z j∣d) :
    t^w∣(residual (a (p*u)) (a (p*j)))^(if p=q then 2 else 1) := by
  obtain ⟨_,_,_,he,_,ht,h₁,h₂⟩ := h
  have hu := positive (Nat.mul_pos hp h₁.1.1)
  have hj' := positive (Nat.mul_pos hp hj.1)
  unfold originFoot at hd
  by_cases hh : p=q
  · rw [if_pos hh] at hd ⊢
    rw [←he hh,←hh] at ht
    rw [←hh] at hd
    exact Nat.dvd_trans ht (origin_compared_square hu hj' hd)
  rw [if_neg hh] at hd ⊢
  rw [Nat.pow_one]
  have hv := Nat.dvd_trans (origin_raw_mono (z:=z) hp hq hj.1 h₂.1.1 hj.1 hz
    (Nat.dvd_refl _) h₂.1.2.2) hd
  exact Nat.dvd_trans ht (origin_compared hu hj' (positive (Nat.mul_pos hq h₂.1.1)) hv)

end A211384Rounding
#print axioms A211384Rounding.OriginAnchor.outside
#print axioms A211384Rounding.origin_compared
#print axioms A211384Rounding.origin_compared_square
#print axioms A211384Rounding.OriginAnchor.opposed
