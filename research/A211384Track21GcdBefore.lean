import A211384Track21GcdRecover

/-!
# If t>l the same rows must also rise on entering the base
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

theorem aligned_before (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hrx : r*x=l) (ho : ¬2∣r) (hl : 2∣l)
    (hz : 1<z) (hz' : z<q-p) (hi : l*(q-p)≤(l+1)*z) :
    mult x z*B ≤ mult x (q-p) ∧ B*a (x*z)<a (x*(q-p)) := by
  have hl' := h.size
  have hp := h.odd
  have hr := Nat.pos_of_mul_pos_right (show 0<r*x by omega)
  have hx := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  have hxl : x≤l := by rw [←hrx];exact Nat.le_mul_of_pos_left _ hr
  have h₀ := mono_product he hx hz (show 0<l+1 by omega) (.inr (by omega)) (by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxl)).trans_lt
      (Nat.mul_lt_mul_of_pos_left hz' (Nat.mul_pos hl' (by omega))))
  have h₁ : (l+1)*z≤q-2 := by
    have := Nat.mul_lt_mul_of_pos_left hz' (show 0<l+1 by omega)
    rw [←h.cofactor.2.1] at this
    omega
  have h₂ := h₀.trans (h.monotone hxl (by rw [h.cofactor.1];exact hi) h₁ (by omega))
  have h₃ : mult x z*B ≤ mult x (q-p) := by
    apply le_trans (Nat.mul_le_mul_right _ h₂)
    rcases eq_or_lt_of_le (show 1≤r from hr) with hr|hr
    · rw [←hr,one_mul] at hrx
      rw [hrx,f.left]
      exact Nat.mul_le_mul_right _ (h.cap le_rfl (by omega) (by omega))
    exact (aligned_odd_window h f he hrx hr ho).1
  refine ⟨h₃,?_⟩
  rw [mult_eq x z,mult_eq x (q-p),←mul_assoc,mul_comm B]
  exact (Nat.mul_le_mul_right _ h₃).trans_lt (Nat.mul_lt_mul_of_pos_left
    (increasing hz') (hx.trans_le (mult_lower (by omega) _)))

theorem aligned_both_windows (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hrx : r*x=l) (hr : 1<r) (ho : ¬2∣r) (hb : 1<B) (hw : l<q-p) :
    mult x (q-p-1)*B ≤ mult x (q-p) ∧ mult x (q-2)*B ≤ mult x (q-p) ∧
    mult x (q-p) ≤ mult x (q-1) ∧
    B*a (x*(q-p-1))<a (x*(q-p)) ∧ B*a (x*(q-2))<a (x*(q-1)) := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have h₀ := h.limits.2.1
  have h₁ : l*(q-p)≤(l+1)*(q-p-1) := by
    rw [Nat.mul_sub (l+1) _ 1,mul_one,Nat.succ_mul]
    omega
  obtain ⟨hu,hv⟩ := aligned_before h f he hrx ho hl (by omega : 1<q-p-1) (by omega) h₁
  obtain ⟨hs,ht,hh⟩ := aligned_odd_window h f he hrx hr ho
  exact ⟨hu,hs,ht,hv,hh⟩

end A211384Track20
#print axioms A211384Track20.aligned_before
#print axioms A211384Track20.aligned_both_windows
