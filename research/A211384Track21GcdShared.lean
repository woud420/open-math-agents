import A211384Track21GcdShift

/-!
# A shared odd divisor forces another loss on the opposite side

Write k=l+1=r s with r,s>1, and t=r d. Then
Q_r(s t)=Q_r(k d) ≤ Q_r(l d) ≤ Q_r(l t).
The corner loss Q_r(s t) ≥ B Q_r(l s t) therefore persists
even after moving the base to l t.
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

theorem aligned_shared_loss (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hs : 1<s)
    (hk : r*s=l+1) (ht : q-p=r*d) :
    mult r (s*(l*(q-p)))*B≤ mult r (s*(q-p)) ∧
      mult r (s*(q-p))≤ mult r (l*d) ∧ mult r (l*d)≤ mult r (l*(q-p)) := by
  have hl := h.limits.2.1
  have hl' := h.size
  have he₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have ho : ¬2∣r := by intro hh;have := dvd_mul_of_dvd_left hh s;omega
  have hr₀ : 0<r := by omega
  have hs₀ : 0<s := by omega
  have hr₁ : r<l := by have := Nat.mul_le_mul_left r (show 2≤ s from hs);rw [mul_two] at this;omega
  have hp := h.odd
  have hq := h.order
  have h₀ := h.left.eq_two_or_odd.resolve_left (by omega)
  have h₁ := h.right.eq_two_or_odd.resolve_left (by omega)
  have hd₀ : 2∣d := (Nat.prime_two.dvd_mul.mp (by omega : 2∣r*d)).resolve_left ho
  have ht₀ := h.grid_gap.1
  have hd : 1<d := by by_contra! hh;rw [show d=0 by omega,mul_zero] at ht;omega
  have hh := grid_corner_ratio (show ¬Decrease ((l+1)*l*(q-p)) by rwa [mul_comm (l+1)])
    ht₀ hk (mul_one l) hr (show 1<l by omega) hs₀ (by decide)
    (.inl (by omega)) (by rw [f.right,f.back])
  rw [one_mul,mul_left_comm l s] at hh
  refine ⟨hh,?_,?_⟩
  · have h₂ := aligned_antitone h f he hb hd hr ht hr₁ le_rfl le_rfl
      (Nat.mul_le_mul_right d (Nat.le_succ l))
    rwa [←hk,mul_comm r s,mul_assoc,←ht] at h₂
  have hu : r*r*(l*d)<l*(l+1)*(q-p) := by
    rw [mul_assoc r r,mul_left_comm r l,←ht,mul_left_comm r l,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hl') (by omega)
  have hv := mono_product he hr₀ (hd.trans_le (Nat.le_mul_of_pos_left _ hl')) hr₀ (.inl ho) hu
  rwa [mul_left_comm r l,←ht] at hv

end A211384Track20
#print axioms A211384Track20.aligned_shared_loss
