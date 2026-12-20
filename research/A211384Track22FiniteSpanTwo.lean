import A211384Track22FiniteSpanCover

/-!
# Two deletions with an arbitrary common factor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_two (h : Prior n) (hp : 1<p) (ht : 2<t) (ho : ¬2∣t)
    (hx : t≤x) (hp' : p≤x)
    (hl : t*x≤(t-2)*w) (hh : p*x≤(p-1)*w) (hn : p*(t*x)≤n) :
    a (t*x)*a (p*x)≤a (p*(t*x)-1)*a w := by
  have ht' := Nat.le_mul_of_pos_right t (by omega : 0<x)
  have hc := Nat.mul_le_mul (by omega : t-2≤t) (by omega : p-1≤x)
  have hd := Nat.mul_le_mul (by omega : t-2≤x) (by omega : p-1≤p)
  rw [Nat.mul_comm x p] at hd
  have he : (p-1)*(t*x)+(t-2)*(p-1)≤p*(t*x) := by
    have hu : p*(t*x)=(p-1)*(t*x)+t*x := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤p)]
    omega
  have hf : (t-2)*(p*x)+(t-2)*(p-1)≤p*(t*x) := by
    rw [Nat.mul_left_comm p t]
    have hu : t*(p*x)=(t-2)*(p*x)+2*(p*x) := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤t)]
    omega
  exact h.span_cover (by omega : 0<t-2) (by omega : 0<p-1) (.inl (by omega)) (by omega)
    (Nat.mul_pos (by omega) (by omega)) hl hh he hf hn

theorem Prior.span_middle (h : Prior n) (hl : 3≤p) (hi : p+2≤r) (hj : r+2≤s) (ht : s<t)
    (hs : ¬2∣s) (hx : 0<x) (hn : p*(r*(s*(t*x)))≤n) :
    a (p*(s*(t*x)))*a (p*(r*(t*x))) ≤ a (p*(r*(s*(t*x)))-1)*a (r*(t*x)) := by
  have hy := Nat.mul_pos (by omega : 0<t) hx
  have h₁ := Nat.le_mul_of_pos_right t hx
  have h₂ := Nat.le_mul_of_pos_left (t*x) (by omega : 0<p)
  have h₃ : s*p≤(s-2)*r := by
    have he := Nat.mul_le_mul_left (s-2) hi
    rw [Nat.mul_add,Nat.mul_comm _ 2] at he
    rw [Nat.sub_mul] at he
    omega
  have h₄ : r*p≤(r-1)*r := by
    rw [Nat.mul_comm _ r]
    exact Nat.mul_le_mul_left _ (by omega)
  have hh := h.span_two (w:=r*(t*x)) (by omega : 1<r) (by omega : 2<s) hs
    (by omega : s≤p*(t*x)) (by omega)
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₃)
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₄)
    (by rw [Nat.mul_left_comm s p,Nat.mul_left_comm r p];exact hn)
  rwa [Nat.mul_left_comm s p,Nat.mul_left_comm r p,
    Nat.mul_left_comm r p] at hh

end A211384Rounding
#print axioms A211384Rounding.Prior.span_two
#print axioms A211384Rounding.Prior.span_middle
