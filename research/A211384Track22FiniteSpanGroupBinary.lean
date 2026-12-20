import A211384Track22FiniteSpanGroupFront

/-!
# Three initial binary factors starting at eleven
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_group_three (h : Prior n) {i j : Nat}
    (hx : 0<x) (hn : x<n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hl : 11≤p) (ha : p<r) (hb : r<s)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k)
    (hu : u≤k) :
    Q 2 i*Q 2 j*Q 2 k*a u≤a (x-1) := by
  have h₁ := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
  have h₂ := Nat.pos_of_mul_pos_left (by omega : 0<r*j)
  have h₃ := Nat.pos_of_mul_pos_left (by omega : 0<s*k)
  have h₄ := span_room_le (by omega : 0<p) hi hk (by omega : 1*p≤1*s)
  have h₅ := span_room_le (by omega : 0<r) hj hk (by omega : 1*r≤1*s)
  obtain ⟨y,he⟩ := (show p*(r*s)∣x from ((Factor.coprime
    (show Factor x p from ⟨hp,i,hi⟩) (show Factor x r from ⟨hr,j,hj⟩) (by omega) |>.mul_right
      (Factor.coprime (show Factor x p from ⟨hp,i,hi⟩) (show Factor x s from ⟨hs,k,hk⟩) (by omega)))).mul_dvd_of_dvd_of_dvd (show p∣x from ⟨i,hi⟩)
      ((Factor.coprime (show Factor x r from ⟨hr,j,hj⟩) (show Factor x s from ⟨hs,k,hk⟩)
        (by omega)).mul_dvd_of_dvd_of_dvd ⟨j,hj⟩ ⟨k,hk⟩))
  rw [Nat.mul_assoc,Nat.mul_assoc] at he
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<p*(r*(s*y)))
  have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hy)
  have hv := lanes_odd hp hr hs (by omega) ha hb (by unfold LaneException;omega)
  have hw := h.lane_product hp.large hr.large hs.large hy'
    (by omega : p*(r*(s*y))<n) hv
  have hi' : i=r*(s*y) := Nat.mul_left_cancel (by omega : 0<p) (hi.symm.trans he)
  have hj' : j=p*(s*y) := Nat.mul_left_cancel (by omega : 0<r)
    (by rw [Nat.mul_left_comm];omega)
  have hk' : k=p*(r*y) := Nat.mul_left_cancel (by omega : 0<s)
    (by rw [Nat.mul_left_comm s p,Nat.mul_left_comm s r];omega)
  rw [←he,←hi',←hj',←hk'] at hw
  rcases hw with hw|hw|hw <;>
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) hw

end A211384Rounding
#print axioms A211384Rounding.Prior.span_group_three
