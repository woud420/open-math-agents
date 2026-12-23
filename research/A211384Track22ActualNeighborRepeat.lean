import A211384Track22ActualNeighborCase

/-!
# Combining the interval descent test with the first failure at scales two and three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem short_row_force (hp : 0 < p) (hb : 0 < b)
    (hw : Q p (b+w)*(a (b+w)-a b) < a b)
    (ht : a (p*(b+w))%a b < accumulated (rowMinimum n p b) b w) :
    Earlier n := by
  by_contra he
  exact ht.not_ge (short_row_budget hp hb hw he)

theorem FirstTilt.odd_row (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    a (n-2)%a (3*z-3) = (Q 2 z+1)*(2*Q 2 z-a (z-1)) ∧
    (¬ Earlier n → accumulated (rowMinimum n 2 (3*z-3)) (3*z-3) 2 ≤
      (Q 2 z+1)*(2*Q 2 z-a (z-1))) := by
  have hn := h.six_eq
  have hv := (h.six_extra hp hz hu).1
  have hs := (h.six_minimal_rise hp hz hu hf).2.1
  have hh := h.six_narrow hp hz hu hf
  rw [←hv] at hh
  have ha := (recover_short_row (by decide : 0 < 2)
    (by omega : 0 < 3*z-3) (by omega : 3*z-3 ≤ 3*z-1) le_rfl hh).2.1
  rw [show 2*(3*z-1)=n-2 by omega,hv,show a (3*z-1)-a (3*z-3) =
    2*Q 2 z-a (z-1) by omega] at ha
  refine ⟨ha,?_⟩
  intro he
  have ht := short_row_budget (by decide : 0 < 2) (by omega : 0 < 3*z-3)
    (w:=2) (by rwa [show 3*z-3+2=3*z-1 by omega]) he
  rwa [show 3*z-3+2=3*z-1 by omega,show 2*(3*z-1)=n-2 by omega,ha] at ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_row_force
#print axioms A211384Rounding.LastFall.FirstTilt.odd_row
