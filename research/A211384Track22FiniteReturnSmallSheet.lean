import A211384Track22FiniteReturnSmallData

/-!
# Converting checked prefix values and isolating the first large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_initial (hi : 26≤i) (hl : 2*a (i-1)<a i) : 1140≤i := by
  apply Nat.le_of_not_lt
  intro hh
  have ht := of_decide_eq_true
    (List.all_eq_true.mp return_certificate.2.2.2.2.1 i (List.mem_range.mpr hh)) hi
  rw [pscompute_get pack_certificate.1 (by omega),pscompute_get pack_certificate.1 (by omega)] at ht
  omega

theorem return_points :
    2400≤Q 2 570 ∧ 43000≤Q 2 1389 ∧
    8292284≤Q 3 924 ∧ 30000000≤Q 5 573 := by
  have ht (k u x : Nat) (hx : 0<x) (hl : x<2869) (hh : u*x<2869)
      (hs : k*psget (pscompute 2866) x ≤ psget (pscompute 2866) (u*x)) :
      k≤Q u x := by
    apply Nat.le_of_mul_le_mul_right _ (positive hx)
    rwa [quot,←pscompute_get pack_certificate.1 hl,←pscompute_get pack_certificate.1 hh]
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := return_certificate
  exact ⟨ht _ _ _ (by decide) (by decide) (by decide) h₁,
    ht _ _ _ (by decide) (by decide) (by decide) h₂,
    ht _ _ _ (by decide) (by decide) (by decide) h₃,
    ht _ _ _ (by decide) (by decide) (by decide) h₄⟩

theorem return_small (hi : 0< i) (hl : i<70) :
    Q 2 i≤33 ∧ Q 4 i≤2400 ∧ Q 6 i≤43000 ∧ Q 5 i≤8288 ∧
      Q 12 i≤30000000 ∧ Q 37 i≤8292284^2 := by
  have ht (k u : Nat) (hh : u*i<2869)
      (hs : psget (pscompute 2866) (u*i) ≤ k*psget (pscompute 2866) i) :
      Q u i≤k := by
    apply Nat.le_of_mul_le_mul_right _ (positive hi)
    rwa [quot,←pscompute_get pack_certificate.1 (by omega : i<2869),
      ←pscompute_get pack_certificate.1 hh]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true
    (List.all_eq_true.mp return_certificate.2.2.2.2.2 i (List.mem_range.mpr hl))
  exact ⟨ht _ _ (by omega) h₁,ht _ _ (by omega) h₂,ht _ _ (by omega) h₃,
    ht _ _ (by omega) h₄,ht _ _ (by omega) h₅,ht _ _ (by omega) h₆⟩

end A211384Rounding
#print axioms A211384Rounding.return_initial
#print axioms A211384Rounding.return_points
#print axioms A211384Rounding.return_small
