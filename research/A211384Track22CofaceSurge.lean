import A211384Track22CofaceSupport

/-!
# A large uncovered modulus or a large earlier greedy step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.face_spike (h : Prior n) (hr : 3≤r) (hs : r≤s) (hx : s≤x)
    (ho : ¬2∣r) (hn : r*(s*x)≤n)
    (hh : a (r*(s*x)-1)^2<modulus (r*(s*x)))
    (hb : C r s x*(a x+(faceShift r x-x)*b)≤a (r*(s*x)-1)*(G r s x*a x)) :
    ∃ d, x<d ∧ d≤faceShift r x ∧ b<modulus d := by
  apply Classical.byContradiction
  intro hm
  have hl : ∀ d, x<d → d≤faceShift r x → modulus d≤b :=
    fun d hd hv=>Nat.le_of_not_gt fun hw=>hm ⟨d,hd,hv,hw⟩
  have he := face_window_fee (by omega : 2≤x) (Nat.le_add_right ..) hl
  exact Nat.not_le_of_lt (h.face_surge hr hs hx ho hn hh)
    (Nat.le_trans (Nat.mul_le_mul_left _ he) hb)

theorem Prior.face_two (h : Prior n) (hr : 3≤r) (hs : r≤s) (hx : s≤x)
    (ho : ¬2∣r) (hn : r*(s*x)≤n)
    (hh : a (r*(s*x)-1)^2<modulus (r*(s*x)))
    (hb : (faceShift r x-x)*b≤a x) :
    G r s x*a (r*(s*x)-1)<2*C r s x ∨
    ∃ d, x<d ∧ d≤faceShift r x ∧ b<modulus d := by
  by_cases ht : G r s x*a (r*(s*x)-1)<2*C r s x
  · exact .inl ht
  apply Or.inr
  apply h.face_spike hr hs hx ho hn hh
  have hu := Nat.mul_le_mul_right (a x) (Nat.le_of_not_gt ht)
  rw [Nat.mul_comm (G ..),Nat.mul_assoc,Nat.mul_assoc] at hu
  apply Nat.le_trans _ hu
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.face_spike
#print axioms A211384Rounding.Prior.face_two
