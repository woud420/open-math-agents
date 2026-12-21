import A211384Track22CofaceWindow

/-!
# The first greedy increment crossing a fixed threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_first_fee (hw : 2≤w) (hy : w≤y)
    (hh : a w+(y-w)*b<a y) :
    ∃ d, w<d ∧ d≤y ∧ b<modulus d ∧ a (d-1)≤a w+(d-1-w)*b := by
  have he : ∃ d, w<d ∧ d≤y ∧ b<modulus d := by
    apply Classical.byContradiction
    intro hn
    exact Nat.not_lt_of_ge (face_window_fee hw hy (fun d hd he=>Nat.le_of_not_lt
      fun h=>hn ⟨d,hd,he,h⟩)) hh
  obtain ⟨d,⟨hd,h₁,h₂⟩,hl⟩ := least_of_exists he
  exact ⟨d,hd,h₁,h₂,face_window_fee hw (by omega)
    (fun i hi he=>Nat.le_of_not_lt fun h=>hl i (by omega) ⟨hi,by omega,h⟩)⟩

theorem orbit_record_fee (hw : 2≤w) (hy : w≤y) (hb : a w≤b)
    (hh : a w+(y-w)*b<a y) :
    ∃ d, w<d ∧ d≤y ∧ b<modulus d ∧ a d≤d*modulus d := by
  obtain ⟨d,hd,h₁,h₂,h₃⟩ := orbit_first_fee hw hy hh
  have h₄ := step_le (by omega : 3≤d)
  refine ⟨d,hd,h₁,h₂,?_⟩
  have h₅ := Nat.mul_le_mul (by omega : d-1-w≤d-2) (Nat.le_of_lt h₂)
  have h₆ : d*modulus d=(d-2)*modulus d+2*modulus d := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_first_fee
#print axioms A211384Rounding.orbit_record_fee
