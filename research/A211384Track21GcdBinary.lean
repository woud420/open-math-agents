import A211384Track21GcdUniversal

/-!
# An aligned fall survives removal of any odd factor

Write l=r*x with r odd. At the earlier product l²t, the r-row
cannot have shrunk. The x-row alone must sustain the full loss.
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

theorem grid_odd_remove (ht : 1<t) (hl : 0<l)
    (he : ¬Decrease (l*(l+1)*t)) (hf : mult l (l*t)*B≤ mult l t)
    (hrx : r*x=l) (hr : ¬2∣r) :
    mult x (x*t)*B ≤ mult x (l*t)*B ∧ mult x (l*t)*B ≤ mult x t := by
  have hr' : 0<r := Nat.pos_of_mul_pos_right (hrx.symm ▸ hl : 0<r*x)
  have hx : 0<x := Nat.pos_of_mul_pos_left (hrx.symm ▸ hl : 0<r*x)
  have ht' : 0<t := by omega
  have hxt := ht.trans_le (Nat.le_mul_of_pos_left _ hx)
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
    (show l<l+1 by omega) hl) ht'
  have h₀ : mult r (x*t)≤ mult r (x*(l*t)) := by
    rw [mul_left_comm x l]
    apply mono_product he hr' hxt hl (.inl hr)
    rw [show r*l*(x*t)=l*l*t by rw [←hrx];ring]
    exact hu
  have h₁ : mult x (x*t)≤ mult x (l*t) := by
    rw [←hrx,mul_assoc r]
    apply mono_product he hx hxt hr' (.inr hr)
    rw [mul_comm x r,hrx,←mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul_left l
      (by rw [←hrx];exact Nat.le_mul_of_pos_left _ hr'))) hu
  refine ⟨Nat.mul_le_mul_right _ h₁,?_⟩
  rw [←hrx,scale_factor r x (Nat.mul_pos (by omega : 0<r*x) ht'),scale_factor r x ht',hrx] at hf
  apply Nat.le_of_mul_le_mul_left _ (hr'.trans_le (mult_lower (Nat.mul_pos hx ht') r))
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right B (Nat.mul_le_mul_right _ h₀)).trans hf

theorem aligned_odd_remove (h : Aligned n p q l V)
    (he : ¬Decrease (l*(l+1)*(q-p))) (f : Aligned.Grid l (q-p) V B)
    (hrx : r*x=l) (hr : ¬2∣r) :
    mult x (x*(q-p))*B ≤ mult x (q-p) := by
  have h₀ := h.monotone (c:=l) le_rfl (i:=p-1) (j:=q-1)
    le_rfl (by have := h.order;omega) (Nat.sub_le ..)
  rw [h.cofactor.1,h.cofactor.2.1,f.across] at h₀
  have h₁ := grid_odd_remove h.grid_gap.1 h.size he
    ((Nat.mul_le_mul_right B h₀).trans_eq f.left.symm) hrx hr
  exact h₁.1.trans h₁.2

theorem aligned_odd_one (h : Aligned n p q l V)
    (he : ¬Decrease (l*(l+1)*(q-p))) (f : Aligned.Grid l (q-p) V B)
    (hl : ¬2∣l) : B=1 := by
  have h₀ := aligned_odd_remove h he f (mul_one l) hl
  have ht := h.grid_gap.1
  have hm : mult 1 (q-p)=1 := Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<q-p))
    (by rw [←mult_eq,one_mul,one_mul])
  rw [one_mul,hm,one_mul] at h₀
  have := f.factor
  omega

theorem aligned_dyadic (h : Aligned n p q l V)
    (he : ¬Decrease (l*(l+1)*(q-p))) (f : Aligned.Grid l (q-p) V B)
    (hb : 1<B) :
    ∃ k r : ℕ, 0<k ∧ ¬2∣r ∧ r*2^k=l ∧
      mult (2^k) (2^k*(q-p))*B ≤ mult (2^k) (q-p) := by
  obtain ⟨k,r,hr,hl⟩ := Nat.exists_eq_two_pow_mul_odd (show l≠0 by have := h.size;omega)
  have ho : ¬2∣r := by obtain ⟨s,hs⟩ := hr;omega
  rw [mul_comm] at hl
  refine ⟨k,r,?_,ho,hl.symm,aligned_odd_remove h he f hl.symm ho⟩
  by_contra! hk
  rw [show k=0 by omega,pow_zero,mul_one] at hl
  have := aligned_odd_one h he f (by rw [hl];exact ho)
  omega

end A211384Track20
#print axioms A211384Track20.grid_odd_remove
#print axioms A211384Track20.aligned_odd_remove
#print axioms A211384Track20.aligned_odd_one
#print axioms A211384Track20.aligned_dyadic
