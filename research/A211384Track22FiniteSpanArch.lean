import A211384Track22Spacing
import A211384Track22Straddle
import A211384Track22JointSpacing
import A211384Track22FivePlace

/-!
# Transfer a tripling quotient between two projected doubling intervals
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Prior.span_arch (h : Prior n) (hu : 1<u) (hx : 0<x) (hm : 0<m)
    (hi : y≤2*x) (hl : x≤m*u) (hh : 3*(m*u)≤2*y) (hn : 2*y<n)
    (ha : Q 2 x≤b) (hb : Q 2 y≤b) : Q 3 u≤b*b := by
  have he := h.scale threePrime hu hm (.inl (by decide)) (by omega)
  apply Nat.le_trans he
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m*u))
  rw [quot,Nat.mul_assoc]
  exact Nat.le_trans (low_chain hx hi hh ha hb)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (term_mono hl)))

theorem Prior.span_arch_bridge (h : Prior n) (hd : 1<d) (hx : 0<x)
    (hi : y≤2*x) (hn : 2*y<n) (hw : 3*(w+2*d)<n)
    (ha : Q 2 x≤b) (hb : Q 2 y≤b) (hc : Q 2 w≤b)
    (hm : 0<m) (hl : x≤m*u) (hh : 3*(m*u)≤2*y)
    (hs : u+2*d≤w) (ht : 2*w+4*d≤3*u) : Q 2 d^2≤b^3 := by
  rw [Nat.pow_two,Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans (h.straddle_three hd hs ht (by omega) hc)
    (Nat.mul_le_mul_left _ (h.span_arch (by omega) hx hm hi hl hh hn ha hb))

theorem Prior.span_arch_fifteen (h : Prior n) (hd : 1<d) (hl : 12*d≤w)
    (hn : 10*w<n) (ha : Q 2 (3*w)≤b) (hb : Q 2 (5*w)≤b)
    (hc : Q 2 w≤b) : Q 2 d^2≤b^3 := by
  let u := (2*w+4*d+2)/3
  have hh : 2*w+4*d≤3*u ∧ 3*u≤2*w+4*d+2 := by unfold u; omega
  refine h.span_arch_bridge hd (by omega) (by omega) (by omega) (by omega)
    ha hb hc (by decide : 0<4) (u:=max u ((3*w+3)/4)) ?_ ?_ ?_ ?_ <;> omega

end A211384Rounding
#print axioms A211384Rounding.Prior.span_arch
#print axioms A211384Rounding.Prior.span_arch_bridge
#print axioms A211384Rounding.Prior.span_arch_fifteen
