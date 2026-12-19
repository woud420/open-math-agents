import A211384Track22WideGap

/-!
# An equality at the common cofactor forced by opposite attaining deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem wide_cancel (hx : 0<x) (hp : 0<p)
    (he : Q p (r*(s*x))*Q p x=Q p (r*x)*Q p (s*x))
    (hf : Q p (s*x)=Q p (r*(s*x))) (hs : 0<s) :
    Q p (r*x)=Q p x := by
  rw [←hf,Nat.mul_comm (Q p (s*x))] at he
  exact Nat.eq_of_mul_eq_mul_right (q_pos hp (Nat.mul_pos hs hx)) he.symm

theorem wide_swap (hx : 0<x) (hq : 0<q) (he : Q q (p*x)=Q q x) :
    Q p (q*x)=Q p x := by
  apply Nat.eq_of_mul_eq_mul_right (q_pos hq hx)
  rw [ratio_swap hx,he,Nat.mul_comm]

theorem wide_inner (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (ho : p≠2 ∨ r≠2) (ho' : q≠2 ∨ s≠2)
    (he : Q p (r*x)=Q p x) (hf : Q q (r*x)=Q q (r*(s*x))) :
    a (p*q*x)=value p q x := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have h₁ := hr.large
  have h₂ := hs.large
  have hh := lt_index h₁ (by omega : 0<x)
  have hv := lt_index h₂ (by omega : 0<r*x)
  rw [Nat.mul_left_comm r s] at h hf
  have ht := h.symm.chain hs ho' (by omega)
  have hu := wide_swap (by omega : 0<r*x) (by omega : 0<q)
    (by omega : Q q (p*(r*x))=Q q (r*x))
  have hn := Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hl := h.before p q x h.pair hx (Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos (by omega) (by omega))) hn)
  have hy := h.before p r (q*x) ⟨h.pair.left,hr,ho⟩
    (by have := lt_index hq (by omega : 0<x);omega)
    (by rw [Nat.mul_assoc,Nat.mul_left_comm r q,←Nat.mul_assoc];exact hn)
  rw [Nat.mul_left_comm r q,hu,he] at hy
  rw [value, Nat.mul_assoc,←quot p (q*x),Nat.le_antisymm hy hl]

end A211384Rounding
#print axioms A211384Rounding.wide_cancel
#print axioms A211384Rounding.wide_swap
#print axioms A211384Rounding.wide_inner
