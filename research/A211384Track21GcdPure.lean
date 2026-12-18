import A211384Track21GcdBinary

/-!
# Any odd divisor larger than one prevents a loss

For l=r·x and odd r>1 the odd multiplier j=rl+1 gives
  rlt < jt,   xjt < l(l+1)t.
Use monotonicity at rlt and xjt, both strictly below the top.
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

theorem grid_odd_factor_one (f : Aligned.Grid l t V B)
    (he : ¬Decrease (l*(l+1)*t)) (ht : 1<t) (hl : 2∣l)
    (hrx : r*x=l) (hr : 1<r) (ho : ¬2∣r) (hx : 0<x) : B=1 := by
  have hr' : 0<r := by omega
  have ht' : 0<t := by omega
  have hl' : 0<l := by rw [←hrx];exact Nat.mul_pos hr' hx
  have hxl : x<l := by rw [←hrx];simpa using Nat.mul_lt_mul_of_pos_right hr hx
  have hrl : r≤l := by rw [←hrx];exact Nat.le_mul_of_pos_right r hx
  have h₀ : mult r (x*t)≤ mult r (l*t) := by
    rw [←hrx,mul_assoc r x]
    apply mono_product he hr' (ht.trans_le (Nat.le_mul_of_pos_left _ hx)) hr' (.inl ho)
    rw [show r*r*(x*t)=r*l*t by rw [←hrx];ring]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right l hrl).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hl')) ht'
  let j := r*l+1
  have hj : 0<j := Nat.succ_pos _
  have hj' : ¬2∣j := by
    have : 2∣r*l := dvd_mul_of_dvd_right hl _
    unfold j
    omega
  have hj₀ : r*(l*t)<j*t := by
    rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ht'
  have hj₁ : x*j*t<l*(l+1)*t := by
    apply Nat.mul_lt_mul_of_pos_right _ ht'
    unfold j
    rw [Nat.mul_succ,←mul_assoc,mul_comm x r,hrx,Nat.mul_succ]
    omega
  have h₁ := mono_product he hx ht hj (.inr hj') hj₁
  have h₂ := (Nat.mul_le_mul_right (a (l*t)) h₀).trans_lt
    (show mult r (l*t)*a (l*t)<a (j*t) by rw [←mult_eq];exact increasing hj₀)
  have h₃ := Nat.mul_le_mul h₁ h₂.le
  rw [←mul_assoc,mul_comm (mult x t),←scale_factor _ _ ht',hrx,f.left,←mult_eq] at h₃
  rw [mul_assoc,show l*(l+1)*t=(l+1)*(l*t) by ring] at hj₁
  have h₄ := h₃.trans_lt (increasing hj₁)
  rw [mult_eq (l+1) (l*t),f.back] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  have hv : 0<V := by
    rw [←f.across]
    exact hl'.trans_le (mult_lower (Nat.mul_pos (Nat.succ_pos _) ht') _)
  have := f.factor
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left
    (show V*B≤V*1 by omega) hv) this

theorem aligned_pure (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) : ∃ k : ℕ, 0<k ∧ l=2^k := by
  obtain ⟨k,r,hk,ho,hr,_⟩ := aligned_dyadic h he f hb
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hr' : 0<r := Nat.pos_of_mul_pos_right (hr.symm ▸ h.size : 0<r*2^k)
  have h₀ : r=1 := by
    by_contra hh
    have := grid_odd_factor_one f he h.grid_gap.1 hl hr (by omega) ho (by positivity)
    omega
  rw [h₀,one_mul] at hr
  exact ⟨k,hk,hr.symm⟩

end A211384Track20
#print axioms A211384Track20.grid_odd_factor_one
#print axioms A211384Track20.aligned_pure
