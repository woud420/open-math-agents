import A211384Track22FixThirteenQR

/-!
# A transfer at scale seventeen through the penultimate low quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem seventeenPrime : IsPrime 17 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<17) hd
  have he : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨
      d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 := by omega
  revert hd
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fix_seventeen_split (hx : 100≤x) (hc : Q 2 x≤b) :
    ∃ z, 17*x≤9*z ∧ 9*z≤17*x+8 ∧ Q 17 x≤b*(Q 3 z*Q 3 (3*z)) := by
  let z := (17*x+8)/9
  have hz : 17*x≤9*z ∧ 9*z≤17*x+8 := by unfold z;omega
  refine ⟨z,hz.1,hz.2,?_⟩
  have hh := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hh
  have hi := Nat.mul_le_mul_left (Q 3 z)
    (Nat.le_trans (term_mono (by omega : z≤2*x)) hh)
  rw [quot] at hi
  have hj := Nat.mul_le_mul_left (Q 3 (3*z)) hi
  rw [quot] at hj
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot]
  exact Nat.le_trans (term_mono (by omega : 17*x≤3*(3*z)))
    (Nat.le_trans hj (Nat.le_of_eq (by ac_rfl)))

theorem Prior.fix_seventeen_low (h : Prior n) (hx : 100≤x)
    (hl : 17*x≤9*z) (hu : 9*z≤17*x+8) (hn : 30*z<n) (hc : Q 2 (17*x)≤b) :
    Q 3 z^2≤b*Q 6 (5*z) := by
  have h₁ := h.scale threePrime (by omega : 1<z) (by decide : 0<5) (.inl (by decide)) (by omega)
  have h₂ := h.scale threePrime (by omega : 1<z) (by decide : 0<9) (.inl (by decide)) (by omega)
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul h₂ h₁) (tri_overlap (by omega)
    (Nat.le_refl _) (by omega) hl (by omega) hc)

theorem Prior.fix_seventeen_high (h : Prior n) (hx : 1<x) (ht : 1000*x≤t)
    (hn : 34*t<n) (hc : Q 2 t≤b) :
    ∃ z, 610*t≤100*z ∧ 100*z≤670*t ∧ Q 3 x^2≤b*Q 5 z := by
  obtain ⟨i,j,hi,hj,h₁,h₂,h₃,h₄⟩ := fix_over (by omega) ht
  have ha := h.scale threePrime hx hi (.inl (by decide)) (by omega)
  have hb := h.scale threePrime hx hj (.inl (by decide)) (by omega)
  let z := (64*t+99)/100
  have hz : 64*t≤100*z ∧ 100*z≤64*t+99 := by unfold z;omega
  have hh := h.scale fivePrime (by omega : 1<z) (by decide : 0<10) (.inl (by decide)) (by omega)
  rw [Nat.pow_two]
  exact ⟨10*z,by omega,by omega,Nat.le_trans (Nat.mul_le_mul hb ha)
    (Nat.le_trans (tri_overlap (by omega) (by omega) h₂ h₃ (by omega) hc)
      (Nat.mul_le_mul_left _ hh))⟩

end A211384Rounding
#print axioms A211384Rounding.seventeenPrime
#print axioms A211384Rounding.fix_seventeen_split
#print axioms A211384Rounding.Prior.fix_seventeen_low
#print axioms A211384Rounding.Prior.fix_seventeen_high
