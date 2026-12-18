import A211384Track20WidthKeep

/-!
# Transfer at every index between the ends of a reduced width

When the multiplier equals the upper cofactor, comparing the endpoints
alone allows the quotient one unit of slack. In the first half use a
multiple of the full width on the image side. In the second half use
a multiple of the half-width on the original side.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem half_bound (he : ¬Decrease n) (hd : 2≤d) (hr : 2≤r) (ho : ¬2∣r)
    (ht : r*(2*d)<n) :
    a (2*d) ≤ mult r (2*d)*a d := by
  have h₀ := mono_product he (by omega : 0<r) hd (by decide : 0<2) (.inl ho)
    (by rwa [mul_assoc])
  have h₁ := increasing.monotone (Nat.mul_le_mul_right d hr)
  rw [mult_eq r d] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ h₀)

private theorem step_lower (hx : 0<x) (hd : x∣i) :
    a i + a x ≤ a (i+x) := by
  have h := increasing (show i< i+x by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (Nat.dvd_sub (term_dvd (dvd_add hd (dvd_refl x))) (term_dvd hd))
  omega

private theorem image_cost (hd : 0<d) (hr : 2≤r) (hi : i≤l*d+d/2) :
    a (r*i)+a d ≤ a ((l+1)*(r*d)) := by
  let j := (r*l+(r-1))*d
  have h₀ : j+d=(l+1)*(r*d) := by
    unfold j
    rw [←Nat.succ_mul,show (r*l+(r-1)).succ=r*l+r by omega]
    ring
  have h₁ : r*i≤j := by
    have h := Nat.mul_le_mul_left r hi
    have h' := Nat.mul_le_mul_left r (show 2*(d/2)≤d by omega)
    have h'' := Nat.mul_le_mul_right d hr
    unfold j
    rw [add_mul,Nat.sub_mul,one_mul, mul_assoc]
    rw [mul_add] at h
    rw [mul_left_comm r 2] at h'
    omega
  rw [←h₀]
  exact (Nat.add_le_add_right (increasing.monotone h₁) _).trans
    (step_lower hd (dvd_mul_left ..))

private theorem interior_cost (he : ¬Decrease n) (hd : 4≤d) (hv : 2∣d)
    (hr : 2≤r) (ho : ¬2∣r) (ht : r*d<n) (hi : l*d+d/2≤ i) :
    mult r d*a (l*d)+a d ≤ mult r d*a i := by
  obtain ⟨x,hx⟩ := hv
  subst d
  have h₀ := half_bound he (by omega : 2≤x) hr ho ht
  have h₁ := step_lower (by omega : 0<x) (show x∣l*(2*x) from
    dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  have h₂ := Nat.mul_le_mul_left (mult r (2*x))
    (h₁.trans (increasing.monotone (by omega : l*(2*x)+x≤ i)))
  rw [mul_add] at h₂
  omega

theorem interior_row (f : ExactWidth n l V (r*d)) (g : ExactWidth n l V d)
    (he : ¬Decrease n) (hd : 4≤d) (hv : 2∣d)
    (hr : 2≤r) (ho : ¬2∣r) (hs : r≤l+1)
    (hi : l*d≤ i) (hj : i≤(l+1)*d) :
    mult r i=mult r d := by
  have hl := f.height
  have h₀ := f.top
  have ht := (Nat.le_mul_of_pos_left (r*d) (show 0<l*(l+1) by positivity)).trans_lt h₀
  have h₁ : mult r d≤V+1 := ((mult_increasing (show 0<d by omega)).monotone hs).trans_eq g.high
  have h₂ := Nat.mul_le_mul_right (a d) h₁
  have h₃ := increasing.monotone hi
  have h₄ := increasing.monotone hj
  have h₅ := increasing.monotone (Nat.mul_le_mul_left r hi)
  have h₆ := increasing.monotone (Nat.mul_le_mul_left r hj)
  rw [mul_left_comm r l, mult_eq l (r*d), f.low, mult_eq r i, mult_eq r d, mul_left_comm] at h₅
  rw [mul_left_comm r (l+1), mult_eq (l+1) (r*d), f.high, mult_eq r i, mult_eq r d,
    mul_left_comm (V+1)] at h₆
  have hx : a (l*d)=V*a d := by rw [mult_eq,g.low]
  have hy : a ((l+1)*d)=(V+1)*a d := by rw [mult_eq,g.high]
  have h₇ : 0<a d := pos _ (by omega)
  have h₈ := Nat.mul_le_mul_left (mult r d) h₄
  have h₉ := Nat.mul_le_mul_left (mult r d) h₃
  rw [hy] at h₈
  rw [hx] at h₉
  by_cases hu : i=(l+1)*d
  · apply Nat.eq_of_mul_eq_mul_right (pos _ ((Nat.mul_pos (by omega : 0<l) (by omega : 0<d)).trans_le hi))
    rw [←mult_eq,hu,mul_left_comm,mult_eq (l+1),f.high,mult_eq r d,hy,mul_left_comm]
  have hi' := increasing (lt_of_le_of_ne hj hu)
  have h₁₀ : mult r d ≤ mult r i := by
    by_contra! hh
    have hh' : 0< mult r i := (by omega : 0<r).trans_le (mult_lower ((Nat.mul_pos (by omega : 0<l) (by omega : 0<d)).trans_le hi) _)
    have hs' := Nat.mul_lt_mul_of_pos_left hi' hh'
    rw [hy,add_mul,one_mul,mul_add] at hs'
    rw [add_mul,one_mul] at h₂
    have h' := Nat.mul_le_mul_right (a d) hh
    rw [Nat.succ_mul] at h'
    have hx' := Nat.mul_le_mul_right (V*a d) hh
    rw [Nat.succ_mul] at hx'
    omega
  by_contra! hh
  have h := Nat.mul_le_mul_right (a i) (lt_of_le_of_ne h₁₀ (Ne.symm hh))
  rw [Nat.succ_mul] at h
  rw [add_mul,one_mul,mul_add] at h₆ h₈
  rw [add_mul,one_mul] at h₂
  rcases le_total i (l*d+d/2) with h'|h'
  · have hc := image_cost (by omega : 0<d) hr h'
    rw [mult_eq r i,mult_eq (l+1),f.high,mult_eq r d,mul_left_comm (V+1),
      add_mul,one_mul,mul_add] at hc
    by_cases hi₀ : i=l*d
    · apply hh
      apply Nat.eq_of_mul_eq_mul_right (pos _ ((Nat.mul_pos (by omega : 0<l) (by omega : 0<d)).trans_le hi))
      rw [←mult_eq,hi₀,mul_left_comm,mult_eq l,f.low,mult_eq r d,hx,mul_left_comm]
    have := increasing (lt_of_le_of_ne hi (Ne.symm hi₀))
    omega
  have hc := interior_cost he hd hv hr ho ht h'
  rw [hx] at hc
  have hx' := increasing (show l*d< i by omega)
  omega

end A211384Track20
#print axioms A211384Track20.half_bound
#print axioms A211384Track20.interior_row
