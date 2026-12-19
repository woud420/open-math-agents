import A211384Track22EndEither
import A211384Track22WideChoice

/-!
# Paying for a jump using two earlier rows at a binary peak
-/
namespace A211384Rounding

variable {s x q m d j t : Nat}

theorem tiny_width (hq : 3≤q) (hl : q≤s) (ho : ¬2∣q)
    (hx : 1<x) :
    ∃ d m, 1<d ∧ d<2*(s*x) ∧ 0<m ∧ q*(s*x)≤m*d ∧
      3*(m*d)<2*q*(2*(s*x)) ∧ 3*d=(6*s-3)*x := by
  let d := (2*s-1)*x
  let m := (q+1)/2
  have hm : 2*m=q+1 := by unfold m;omega
  have hd : d=2*(s*x)-x := by unfold d;rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
  have hs := Nat.mul_le_mul_right x hl
  have ht := Nat.mul_le_mul_right x hq
  have h₁ : 2*(m*d) = q*(2*(s*x)-x)+d := by
    rw [←Nat.mul_assoc,hm,Nat.succ_mul,hd]
  rw [Nat.mul_sub,Nat.mul_left_comm q 2] at h₁
  have h₂ := Nat.mul_le_mul_right (s*x) hq
  have h₃ := Nat.mul_le_mul_right x (by omega : 1≤q)
  rw [Nat.one_mul] at h₃
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q 2]
  refine ⟨d,m,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_mul,Nat.mul_assoc]
  omega

theorem Prior.interp_tiny_row (h : Prior (2*q*(2*(s*x)))) (hq : 3≤q) (hl : q≤s)
    (ho : ¬2∣q) (hx : 1<x) (ht : 1<t) (hj : 0<j) (hu : ¬2∣j)
    (hv : 2*(s*x)≤j*t) (hw : 2*(j*t)≤(6*s-3)*x)
    (hc : Q 2 (q*(s*x))=Q 2 t) :
    a (2*(s*x))≤Q 2 (q*(2*(s*x)))*a (2*(s*x)-1) := by
  obtain ⟨d,m,hd,hi,hm,h₁,h₂,h₃⟩ := tiny_width hq hl ho hx
  have h₄ := Nat.le_mul_of_pos_left d hm
  have h₅ := h.row (by decide : 0<2) hj ht (.inr hu) (by omega)
  have h₆ := Nat.mul_le_mul_right (a (j*t)) h₅
  rw [quot] at h₆
  have h₇ := Nat.le_trans (Nat.mul_le_mul_left (Q 2 t) (term_mono hv))
    (Nat.le_trans h₆ (term_mono (by omega : 2*(j*t)≤3*d)))
  have h₈ := Nat.le_trans (Nat.mul_le_mul h₇ (term_mono h₁))
    (h.product (by decide : 0<3) hm hd (.inl (by decide)) h₂)
  have h₉ := Nat.le_trans h₈ (Nat.mul_le_mul (term_mono (Nat.le_of_lt h₂))
    (term_mono (show d≤2*(s*x)-1 by omega)))
  rw [←hc,Nat.mul_right_comm,quot,←Nat.mul_left_comm q 2 (s*x),
    Nat.mul_comm (a (q*_))] at h₉
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q)
    (by omega : 0<2*(s*x))))
  rw [Nat.mul_right_comm,quot,←Nat.mul_assoc 2 q]
  exact h₉

end A211384Rounding
#print axioms A211384Rounding.tiny_width
#print axioms A211384Rounding.Prior.interp_tiny_row
