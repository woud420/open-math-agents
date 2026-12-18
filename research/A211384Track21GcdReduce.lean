import A211384Track21GcdWindow
import A211384Track20WidthReduce

/-!
# Rigidity under a proper reduction of the width

At t=rd the r-row must fall between ld and (l+1)d, unless both
coefficients become V and V+1 at d and the l-row has a plateau.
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

theorem aligned_reduce (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) :
    mult r ((l+1)*d)< mult r (l*d) ∨
    (mult l d=V ∧ mult (l+1) d=V+1 ∧
      mult r (l*d)=B*mult r d ∧ mult r ((l+1)*d)=B*mult r d) := by
  have hl₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hd₀ : 0<d := by omega
  have hx := h.size.trans (mult_lower hd₀ l)
  have h₀ := aligned_subrow_cap h he hl₀ hd hr ht
  have h₁ : mult l d < mult (l+1) d := mult_increasing hd₀ (Nat.lt_succ_self _)
  have h₂ := factor_identity l r hd₀
  have h₃ := factor_identity (l+1) r hd₀
  let C := B*mult r d
  have hc : 0<C := Nat.mul_pos f.factor ((show 0<r by omega).trans_le (mult_lower hd₀ r))
  rw [←ht,f.left,show mult r d*(V*B)=V*C by unfold C;ring] at h₂
  rw [←ht,f.right,show mult r d*((V+1)*B)=V*C+C by unfold C;ring] at h₃
  have h₄ : C≤ mult r (l*d) := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ h₀).trans_eq h₂.symm) hx
  refine or_iff_not_imp_left.mpr fun hh => ?_
  have h₅ : mult r (l*d)≤ mult r ((l+1)*d) := le_of_not_gt hh
  have h₆ := Nat.mul_le_mul h₁ h₅
  rw [Nat.succ_mul,h₂,h₃] at h₆
  have hs : mult r (l*d)=C := by omega
  rw [hs] at h₂
  have ha := Nat.eq_of_mul_eq_mul_right hc h₂
  rw [ha] at h₁
  have hx' : mult (l+1) d=V+1 := le_antisymm (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (hs ▸ h₅)).trans_eq
      (h₃.trans (Nat.succ_mul V C).symm)) hc) h₁
  rw [hx',←Nat.succ_mul] at h₃
  exact ⟨ha,hx',hs,Nat.eq_of_mul_eq_mul_left (Nat.succ_pos V) h₃⟩

theorem aligned_plateau (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hy : r*l<y) (hy' : y<r*(l+1)) (ho : ¬2∣y) (hc : c∣l) :
    mult c (y*d)=mult c d ∧ mult l (y*d)=V := by
  have hl := h.size
  have hv := ((aligned_reduce h f he hb hd hr ht).resolve_left h₀.not_gt).1
  have hi : p-1<y*d := by
    rw [h.cofactor.1,ht,←mul_assoc,mul_comm l r]
    exact Nat.mul_lt_mul_of_pos_right hy (by omega)
  have hj : y*d<(l+1)*(q-p) := by
    rw [ht,←mul_assoc,mul_comm (l+1) r]
    exact Nat.mul_lt_mul_of_pos_right hy' (by omega)
  have hu := Nat.mul_lt_mul_of_pos_left hj hl
  rw [←mul_assoc l (l+1)] at hu
  rw [←h.cofactor.2.1] at hj
  have hm := mono_product he hl hd (show 0<y by omega) (.inr ho) (by rwa [mul_assoc])
  have hh := le_antisymm hm ((h.cap le_rfl (by have := h.odd;omega) (by omega)).trans_eq hv.symm)
  exact ⟨(equal_subrow he hd (by omega) ho hl hu hh hc).symm,hh.symm.trans hv⟩

end A211384Track20
#print axioms A211384Track20.aligned_reduce
#print axioms A211384Track20.aligned_plateau
