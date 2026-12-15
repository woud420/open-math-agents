import A211384ScaleLongEvery

/-!
# No divisibility or alignment in the product test through 150000
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y n t z b H : ℕ}

theorem free_strict (hy : 26≤y) (hs : y≤150000) (hg : 1<a y-a z)
    (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) :
    a x*a y < (a x-a t)*(a y-a z)*a n :=
  (long_strict_gap hy hs hg ht hl hz le_rfl (dvd_mul_left y x)).trans_le
    (Nat.mul_le_mul_left _ (increasing.monotone hxy))

theorem free_descent (hy : 26≤y) (hs : y≤150000) (hc : ¬y.Prime)
    (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n)
    (hp : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    z=y-1 ∧ Bad y ∧ Earlier n := by
  have h₀ : a y-a z≤1 := le_of_not_gt fun h =>
    hp.not_gt (free_strict hy hs h ht hl hz hxy)
  have h₁ := increasing hz
  have h₂ : z=y-1 := by
    by_contra h
    have h₃ := increasing (show z<y-1 by omega)
    have h₄ := increasing (show y-1<y by omega)
    omega
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by rw [←h₂];omega⟩
  exact ⟨h₂,h₃,y,by nlinarith,h₃⟩

theorem free_corner (hy : 26≤y) (hs : y≤150000) (hc : ¬y.Prime)
    (hu : Bad n) (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hp : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b) :
    z=y-1 ∧ Bad y ∧ Earlier n := by
  apply free_descent hy hs hc ht hl hz hxy
  by_contra! h₀
  rw [ha,←Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₀
  have h₃ := Nat.lt_of_mul_lt_mul_right h₀
  have h₄ := corner_residue hu hl hz ha hb h₁ h₂
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) ((Nat.modEq_iff_dvd' h₃.le).mp h₄.symm)
  omega

end A211384Global
#print axioms A211384Global.free_strict
#print axioms A211384Global.free_descent
#print axioms A211384Global.free_corner
