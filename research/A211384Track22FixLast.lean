import A211384Track22FixPlan

/-!
# A terminal interval from any of three integer multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_last (h : Prior n) (hm : 3≤m) (hu : m≤5) (hx : 1<x)
    (ht : 1000*x≤t) (hn : 3*m*t+100*x<n) (hc : Q 2 t≤b) :
    Q m x^2*a t≤b*a (3*m*t+100*x) := by
  have hh : m=3 ∨ m=4 ∨ m=5 := by omega
  rcases hh with rfl|rfl|rfl
  · let z := (3*(t+2*x)+4)/5
    have hz : 3*(t+2*x)≤5*z ∧ 5*z≤3*(t+2*x)+4 := by unfold z;omega
    exact h.fix_last_window (by decide) hx (by omega : 1<z) (by omega)
      hz.1 (by omega) (by omega) hn hc
  · let z := (4*(t+2*x)+8)/9
    have hz : 4*(t+2*x)≤9*z ∧ 9*z≤4*(t+2*x)+8 := by unfold z;omega
    exact h.fix_last_window (by decide) hx (by omega : 1<z) (by omega)
      hz.1 (by omega) (by omega) hn hc
  let z := (5*(t+2*x)+12)/13
  have hz : 5*(t+2*x)≤13*z ∧ 13*z≤5*(t+2*x)+12 := by unfold z;omega
  exact h.fix_last_window (by decide) hx (by omega : 1<z) (by omega)
    hz.1 (by omega) (by omega) hn hc

theorem fix_odd_center (hd : 1<d) (hx : 5*d≤x) :
    ∃ j, 0<j ∧ ¬2∣j ∧ j*d≤x ∧ x≤(j+2)*d ∧ 2*((j+2)*d)≤3*(j*d) := by
  obtain ⟨j,hj,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x-2*d+1)
  have hi : 4≤j := by
    by_cases he : j≤3
    · have := Nat.mul_le_mul_right d he;omega
    omega
  have hh := Nat.mul_le_mul_right d hi
  exact ⟨j,hj,ho,by omega,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega⟩

theorem Prior.fix_low_cube (h : Prior n) (hd : 1<d) (hx : 5*d≤x)
    (hn : 3*x<n) (hc : Q 2 x≤b) :
    ∃ z, 1<z ∧ z≤x ∧ Q 2 d^2≤b*Q 3 z := by
  obtain ⟨j,hj,ho,h₁,h₂,h₃⟩ := fix_odd_center hd hx
  have hi := Nat.le_mul_of_pos_left d hj
  have ha := h.scale twoPrime hd hj (.inr ho) (by omega)
  have hb := h.scale twoPrime hd (by omega : 0<j+2) (.inr (by omega)) (by omega)
  rw [Nat.pow_two]
  exact ⟨j*d,by omega,h₁,Nat.le_trans (Nat.mul_le_mul hb ha)
    (tri_overlap (by omega) (Nat.le_refl _) (by omega) h₂ h₃ hc)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_last
#print axioms A211384Rounding.fix_odd_center
#print axioms A211384Rounding.Prior.fix_low_cube
