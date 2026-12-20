import A211384Track22FiniteFourStrict

/-!
# Converting four ordered prime divisors into a restricted support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.four_corner (h : Prior n) (hn : 2*x≤n) (hc : FourOddSupport p r s t x)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (ha : p<r) (hb : r<s) (hd : s<t)
    (hx : 0<x) (hy : x=p*(r*(s*(t*y))))
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x)))
    (hh : a (2*x-1)^3<8*a (2*(2*x))) : FourCorner p r s t := by
  have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (hy ▸ hx : 0<p*(r*(s*(t*y)))))))
  have h₁ := Nat.mul_le_mul (by omega : 6≤t) hy'
  have h₂ := Nat.mul_le_mul (by omega : 5≤s) h₁
  have h₃ := Nat.mul_le_mul (by omega : 4≤r) h₁
  have h₄ := Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s) hy')
  have h₅ := Nat.mul_le_mul hl h₂
  have h₆ := Nat.mul_le_mul hl h₃
  have h₇ := Nat.mul_le_mul hl h₄
  have h₈ := Nat.mul_le_mul (by omega : 4≤r) h₂
  exact h.four_strict hn hc hp hr hs ht hl ha hb hd hy
    (j:=p*(s*(t*y))) (k:=p*(r*(t*y))) (m:=p*(r*(s*y)))
    (by rw [hy];ac_rfl) (by rw [hy];ac_rfl) (by rw [hy];ac_rfl)
    (by omega) (by omega) (by omega) (by omega) he hf hh

def FiveOdd (z : Nat) :=
  ∃ p r s t j, Factor z p ∧ Factor z r ∧ Factor z s ∧ Factor z t ∧ Factor z j ∧
    2<p ∧ p<r ∧ r<s ∧ s<t ∧ 2<j ∧ j≠p ∧ j≠r ∧ j≠s ∧ j≠t

def EvenCorner (z : Nat) :=
  ∃ t y, FourCorner 3 5 7 t ∧ 0<y ∧ z=210*(t*y) ∧ FourOddSupport 3 5 7 t z

end A211384Rounding
#print axioms A211384Rounding.Prior.four_corner
