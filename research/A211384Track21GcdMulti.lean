import A211384Track21GcdOddPair

/-!
# Large jumps at every proper divisor of the opposite cofactor

For l+1=r s and 1<s<l+1 the r-row is antitone on the band
l t ≤ r x ≤ (l+1)t. Its minimum there already dominates
the final r-row by the entire loss factor. Consequently no
multiple m x just below s l t can come within that factor.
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

theorem aligned_odd_window_loss (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hs : 1<s) (hk : r*s=l+1)
    (hi : l*(q-p)≤r*x) (hj : x≤ s*(q-p))
    (hy : 0<y) (hu : y*x<l*(s*(q-p))) :
    B*a (y*x)<a (l*(s*(q-p))) := by
  have hl := h.limits.2.1
  have ht := h.grid_gap.1
  have he₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have ho : ¬2∣r := by intro hh;have := dvd_mul_of_dvd_left hh s;omega
  have hr₀ : 0<r := by omega
  have hs₀ : 0<s := by omega
  have hr₁ : r<l := by have := Nat.mul_le_mul_left r (show 2≤ s from hs);rw [mul_two] at this;omega
  have hx : 1<x := by
    by_contra! hh
    have h₀ := Nat.mul_le_mul_left r hh
    have h₁ := Nat.le_mul_of_pos_right l (show 0<q-p by omega)
    rw [mul_one] at h₀
    omega
  have hh := grid_corner_ratio (show ¬Decrease ((l+1)*l*(q-p)) by rwa [mul_comm (l+1)])
    ht hk (mul_one l) hr (show 1<l by omega) hs₀ (by decide)
    (.inl (by omega)) (by rw [f.right,f.back])
  rw [one_mul] at hh
  have h₁ := aligned_all_antitone h f he hb hr₀ hr₁ hi (by rw [←mul_assoc,hk]) hj
  have ht' : r*(l*(s*(q-p)))=l*(l+1)*(q-p) := by rw [←hk];ring
  have hu' := (Nat.mul_lt_mul_of_pos_left hu hr₀).trans_eq ht'
  have h₂ := mono_product he hr₀ hx hy (.inl ho) (by rwa [mul_assoc])
  have h₃ := Nat.mul_le_mul_right (a (y*x)) (hh.trans (h₁.trans h₂))
  rw [←mult_eq,mul_assoc] at h₃
  have h₄ := h₃.trans_lt (increasing hu')
  rw [←ht',mult_eq r (l*(s*(q-p)))] at h₄
  exact Nat.lt_of_mul_lt_mul_left h₄

end A211384Track20
#print axioms A211384Track20.aligned_odd_window_loss
