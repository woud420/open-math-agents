import A211384Track22FiniteSlotPairs

/-!
# A square root term in the cubic inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slot_root_aux (hu : 0<u) (hv : 0<v) (hd : d≤u*v) :
    a (Nat.sqrt d)≤a u*a v := by
  have h₁ := Nat.sqrt_le d
  rcases Nat.le_total u v with h|h
  · have h₂ : Nat.sqrt d≤v := Nat.le_of_not_lt fun hh=>Nat.not_lt_of_ge
      (Nat.le_trans h₁ hd) (Nat.mul_lt_mul_of_lt_of_lt (by omega) hh)
    exact Nat.le_trans (term_mono h₂) (Nat.le_mul_of_pos_left _ (positive hu))
  have h₂ : Nat.sqrt d≤u := Nat.le_of_not_lt fun hh=>Nat.not_lt_of_ge
    (Nat.le_trans h₁ hd) (Nat.mul_lt_mul_of_lt_of_lt hh (by omega))
  exact Nat.le_trans (term_mono h₂) (Nat.le_mul_of_pos_right _ (positive hv))

theorem slot_root (hp : p≤r*s) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hx : 0<x) (he : d=p*(r*(s*(t*(u*x))))) :
    a (Nat.sqrt d)≤a (r*(s*(u*x)))*a (r*(s*(t*x))) := by
  have ha := Nat.le_trans hp (Nat.le_mul_of_pos_right _ hx)
  apply slot_root_aux (Nat.mul_pos hr (Nat.mul_pos hs (Nat.mul_pos hu hx)))
    (Nat.mul_pos hr (Nat.mul_pos hs (Nat.mul_pos ht hx)))
  rw [he]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ha) (Nat.le_of_eq (by ac_rfl))

def RootCharge (z : Nat) := a (Nat.sqrt z)*modulus z≤a (z-1)^3

theorem Prior.slot_initial (h : Prior n) (hn : 210*x≤n) (hx : 0<x)
    (hc : OddSupport 3 5 7 x) : RootCharge (210*x) := by
  have hu := h.slot_pair_four (by decide : 3≤3) (by decide : 3<5)
    (by decide : 5<7) (by decide) hx hc (by omega) hn
  have hi := Nat.mul_le_mul_right x (by omega : 210≤3*5*(3*7*x))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (slot_root_aux
    (by omega : 0<3*(5*x)) (by omega : 0<3*(7*x))
    (Nat.le_trans hi (Nat.le_of_eq (by ac_rfl))))) hu

end A211384Rounding
#print axioms A211384Rounding.slot_root_aux
#print axioms A211384Rounding.slot_root
#print axioms A211384Rounding.Prior.slot_initial
