import A211384Track21GcdGap
import A211384Track21GcdInner
import A211384Direct20Split

/-!
# Dividing an aligned width by a small factor

For t=rd the odd multiple (rl+1)d lies inside [lt,(l+1)t).
Thus the l-row at d is at most V even when the l-row at t exceeds V.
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
open A211384Direct20

theorem aligned_subrow_cap (h : Aligned n p q l V)
    (he : ¬Decrease (l*(l+1)*(q-p))) (hl : 2∣l)
    (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) :
    mult l d≤V := by
  let j := r*l+1
  have hj : 0<j := Nat.succ_pos _
  have ho : ¬2∣j := by
    have := dvd_mul_of_dvd_right hl r
    unfold j
    omega
  have hi : p-1<j*d := by
    rw [h.cofactor.1,ht]
    unfold j
    rw [Nat.succ_mul,mul_comm r l,←mul_assoc]
    omega
  have hk : j*d<(l+1)*(q-p) := by
    rw [ht,←mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    unfold j
    rw [Nat.succ_mul,mul_comm r l]
    omega
  have h₀ := mono_product he h.size hd hj (.inr ho)
    (by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left hk h.size)
  rw [←h.cofactor.2.1] at hk
  exact h₀.trans (h.cap le_rfl (by have := h.odd;omega) (by omega))

theorem aligned_subrow_bound (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) (hl : r<l) :
    B*mult r d< mult l d ∧ mult l d≤V ∧
    B*mult r d≤ mult r (l*d) ∧ mult r (l*d)<V := by
  have hl₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hd₀ : 0<d := by omega
  have h₀ := aligned_subrow_cap h he hl₀ hd hr ht
  have h₁ : B*mult r d< mult l d := by
    have h₂ := aligned_short h f he hb (d:=d) (by rw [ht];exact Nat.mul_le_mul_right _ (by omega))
    have h₃ : q-p+d≤l*d := by rw [ht,←Nat.succ_mul];exact Nat.mul_le_mul_right _ hl
    have h₄ := h₂.trans_le (increasing.monotone h₃)
    rw [ht,mult_eq r d,mult_eq l d,←mul_assoc] at h₄
    exact Nat.lt_of_mul_lt_mul_right h₄
  have h₂ := factor_identity l r hd₀
  rw [←ht,f.left,show mult r d*(V*B)=V*(B*mult r d) by ring] at h₂
  have hx : 0< mult l d := h.size.trans (mult_lower hd₀ l)
  refine ⟨h₁,h₀,Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ h₀).trans_eq h₂.symm) hx,?_⟩
  exact Nat.lt_of_mul_lt_mul_left
    (h₂.trans_lt ((Nat.mul_lt_mul_of_pos_left h₁ (hx.trans_le h₀)).trans_eq (mul_comm ..)))

end A211384Track20
#print axioms A211384Track20.aligned_subrow_cap
#print axioms A211384Track20.aligned_subrow_bound
