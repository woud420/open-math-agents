import A211384Track21GcdBinary

/-!
# A jump forced just beyond the grid base

If x·y lies in [lt,(l+1)t] with x<l, the earlier product
x(x+1)y gives a strict upper bound on the x-row. In the equality
case x=l−1 is odd, so the earlier square x²y works instead.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem grid_inner (f : Aligned.Grid l t V B) (hl : 2∣l)
    (he : ¬Decrease (l*(l+1)*t)) (ht : 1<t)
    (hx : 0<x) (hxl : x<l) (hy : t<y)
    (hi : l*t≤x*y) (hj : x*y≤(l+1)*t) : B*a t<a y := by
  have hky := Nat.mul_pos (Nat.succ_pos l) (by omega : 0<t)
  have hu : (x+1)*(x*y)≤l*((l+1)*t) := Nat.mul_le_mul hxl hj
  have h₀ : mult x y < V := by
    rcases hu.eq_or_lt with hu|hu
    · have h₁ : x+1=l := by
        by_contra! hh
        have h₂ := Nat.mul_lt_mul_of_pos_right (show x+1<l by omega) hky
        exact (lt_irrefl _ (((Nat.mul_le_mul_left _ hj).trans_lt h₂).trans_eq hu.symm))
      rw [h₁] at hu
      have h₂ := Nat.eq_of_mul_eq_mul_left (show 0<l by omega) hu
      have h₃ := mono_product he hx (ht.trans hy) hx (.inl (by omega))
        (by rw [mul_assoc,h₂,mul_assoc];exact Nat.mul_lt_mul_of_pos_right hxl hky)
      rw [h₂] at h₃
      rw [←f.across]
      exact h₃.trans_lt (mult_increasing hky hxl)
    have h₁ := mono_product he (show 0<x+1 by omega) (ht.trans hy) hx (by omega)
      (by rw [mul_assoc,mul_assoc];exact hu)
    have h₂ := increasing hu
    rw [show l*((l+1)*t)=(l+1)*(l*t) by ring,
      mult_eq (x+1) (x*y),mult_eq (l+1) (l*t),f.back] at h₂
    have h₃ := Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul h₁ (increasing.monotone hi)).trans_lt h₂)
    have h₄ : mult x y < mult (x+1) y :=
      mult_increasing (by omega : 0<y) (show x<x+1 by omega)
    omega
  have h₁ := increasing.monotone hi
  rw [mult_eq l t,f.left,mult_eq x y,mul_assoc] at h₁
  exact Nat.lt_of_mul_lt_mul_left
    (h₁.trans_lt (Nat.mul_lt_mul_of_pos_right h₀ (pos _ (by omega))))

theorem grid_next (f : Aligned.Grid l t V B) (hl : 2∣l)
    (he : ¬Decrease (l*(l+1)*t)) (ht : 1<t) (hlt : t<l) :
    B*a t<a (t+1) := by
  let j := (l*t-1)/(t+1)
  have h₀ : 0<l*t := Nat.mul_pos (by omega) (by omega)
  have h₁ := Nat.div_add_mod (l*t-1) (t+1)
  have h₂ := Nat.mod_lt (l*t-1) (show 0<t+1 by omega)
  have h₃ : (j+1)*(t+1)=(t+1)*((l*t-1)/(t+1))+(t+1) := by unfold j;ring
  have hj : j+1<l := by
    by_contra! hh
    have := Nat.mul_le_mul_right (t+1) hh
    rw [Nat.mul_succ l,h₃] at this
    omega
  apply grid_inner f hl he ht (show 0<j+1 from Nat.succ_pos _) hj (show t<t+1 by omega) (by omega)
  rw [Nat.succ_mul l]
  omega

theorem aligned_short (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hw : q-p≤(l-1)*d) :
    B*a (q-p)<a (q-p+d) := by
  have ht := h.grid_gap.1
  have hl : 2∣l := by by_contra ho;have := aligned_odd_one h he f ho;omega
  have hl₀ := h.limits.2.1
  have hd : 0<d := Nat.pos_of_mul_pos_left (show 0<(l-1)*d by omega)
  rcases lt_or_ge (q-p) l with ht'|ht'
  · exact (grid_next f hl he ht ht').trans_le (increasing.monotone (by omega))
  let j := (q-p-1)/(l-1)
  have hj : j<d := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<l-1)).mpr
    rw [mul_comm]
    omega
  have h₁ := Nat.div_add_mod (q-p-1) (l-1)
  have h₂ := Nat.mod_lt (q-p-1) (by omega : 0<l-1)
  have h₃ : (l-1)*(q-p+(j+1)) =
      l*(q-p)-(q-p)+(l-1)*((q-p-1)/(l-1))+(l-1) := by
    unfold j
    rw [mul_add,mul_add _ _ 1,mul_one,Nat.sub_mul,one_mul,add_assoc]
  apply lt_of_lt_of_le _ (increasing.monotone (show q-p+(j+1)≤q-p+d by omega))
  apply grid_inner f hl he ht (show 0<l-1 by omega) (by omega) (show q-p<q-p+(j+1) from Nat.lt_add_of_pos_right (Nat.succ_pos _))
  · omega
  rw [Nat.succ_mul l]
  have := Nat.le_mul_of_pos_left (q-p) h.size
  omega

end A211384Track20
#print axioms A211384Track20.grid_inner
#print axioms A211384Track20.grid_next
#print axioms A211384Track20.aligned_short
