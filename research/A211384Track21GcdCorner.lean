import A211384Track21GcdAligned

/-!
# The total fall in the rectangle forces an equal or larger fall at every top corner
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

theorem grid_corner_ratio (he : ¬Decrease (l*k*t)) (ht : 1<t)
    (hl : r*x=l) (hk : s*y=k) (hr : 1<r) (hs : 1<s)
    (hx : 0<x) (hy : 0<y) (ho : ¬2∣l ∨ ¬2∣k)
    (hf : mult l t=mult l (k*t)*B) :
    mult r (s*(x*(y*t)))*B ≤ mult r (x*(y*t)) := by
  have hk₀ : 0<k := by rw [←hk];exact Nat.mul_pos (by omega) hy
  have ht₀ : 0<t := by omega
  have ht₁ := Nat.mul_pos hk₀ ht₀
  have h₀ : mult x t≤ mult x (k*t) := by
    apply mono_product he hx ht hk₀
    · exact ho.imp_left fun h hh => h (hl ▸ dvd_mul_of_dvd_right hh _)
    have hl' : x<l := by rw [←hl];simpa using Nat.mul_lt_mul_of_pos_right hr hx
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hl' hk₀) ht₀
  have h₁ : mult r (x*t)≤ mult r (x*(y*t)) := by
    rw [mul_left_comm x y]
    apply mono_product he (by omega) (ht.trans_le (Nat.le_mul_of_pos_left _ hx)) hy
    · exact ho.imp (fun h hh => h (hl ▸ dvd_mul_of_dvd_left hh _))
        (fun h hh => h (hk ▸ dvd_mul_of_dvd_right hh _))
    have h₀' : y<k := by rw [←hk];simpa using Nat.mul_lt_mul_of_pos_right hs hy
    rw [show r*y*(x*t)=l*y*t by rw [←hl];ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₀'
      (by rw [←hl];exact Nat.mul_pos (by omega) hx)) ht₀
  rw [←hl,scale_factor _ _ ht₀,scale_factor _ _ ht₁,
    show x*(k*t)=s*(x*(y*t)) by rw [←hk];ring] at hf
  apply Nat.le_of_mul_le_mul_right (c:=mult x t) _ (hx.trans_le (mult_lower ht₀ x))
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right B (Nat.mul_le_mul_left _ h₀)).trans
    (hf.ge.trans (Nat.mul_le_mul_right _ h₁))

theorem reduced_top (ht : 0<t) (hp : 0<p) (hq : 0<q)
    (hu : upperG p q t=1) : mult p t=mult p (q*t)*factorG p q t := by
  have h := upperG_eq hp hq ht
  rw [hu,one_mul] at h
  apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hq ht))
  rw [pair_budget,mul_right_comm (mult p ..),←mult_eq,h,mul_assoc p q]

end A211384Track20
#print axioms A211384Track20.grid_corner_ratio
#print axioms A211384Track20.reduced_top
