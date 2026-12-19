import A211384Track22SpanDrop

/-!
# Quotients of all allowed divisors of the square predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def SquareLow (t r : Nat) :=
  ∀ d u, 1<d → r*r-1=u*d → (t≠2 ∨ ¬2∣u) → (r-1)*2*Q t d<r*Q t r

theorem Prior.square_low (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hl : 5≤r) (hn : t*(r*r)<n)
    (he : Q t (r*r)=Q t r) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) : SquareLow t r := by
  intro d u hd hf ho
  have ht := hs.large
  have h₁ := Nat.mul_le_mul_right r hl
  have h₂ : t*(r*r-1)≤t*(r*r)-1 := by rw [Nat.mul_sub_one];omega
  have h₃ := h.scale hs hd (by apply Nat.pos_of_mul_pos_right (b:=d);omega) ho
    (by rw [←hf];omega)
  rw [←hf] at h₃
  have h₄ := Nat.mul_le_mul_right (a (r*r-1)) h₃
  rw [quot] at h₄
  have h₅ := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (Nat.le_trans h₄ (term_mono h₂))) hh
  rw [←quot t (r*r),he] at h₅
  have hv := square_control hr hl (by omega : 0<r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at hv
  have ha := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₅ (by omega : 0<r-1))
    (by rw [Nat.mul_left_comm (r-1)];exact Nat.mul_le_mul_left _ hv)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_left_comm (Q t r),←Nat.mul_assoc] at ha
  exact Nat.lt_of_mul_lt_mul_right ha

end A211384Rounding
#print axioms A211384Rounding.Prior.square_low
