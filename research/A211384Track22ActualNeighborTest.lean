import A211384Track22ActualNeighborEqual

/-!
# A descent test using the upper jump without either neighboring quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def upperWindow (n z : ℕ) : Prop :=
  let d := a (n-2)-a (n-4)
  let w := a (3*z-3)
  (Q 2 z+1)*(2*Q 2 z-a (z-1)) < d%w+2*(Q 2 z+1-d/w)

theorem FirstTilt.odd_without_quotient (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    a (3*z-2) = a (3*z-3)+1 ↔ upperWindow n z := by
  have hn := h.six_eq
  have hv := (h.six_extra hp hz hu).1
  have hs := (h.six_minimal_rise hp hz hu hf).2.1
  have hh := h.six_narrow hp hz hu hf
  rw [←hv] at hh
  have he := short_quotient_window (by decide : 0 < 2)
    (by omega : 0 < 3*z-3) (by omega : 3*z-3+1=3*z-2) (by omega : 3*z-2<3*z-1) hh
  dsimp only at he
  rw [show 2*(3*z-1)=n-2 by omega,show 2*(3*z-2)=n-4 by omega,
    hv,show a (3*z-1)-a (3*z-3) = 2*Q 2 z-a (z-1) by omega] at he
  exact he

theorem FirstTilt.odd_window_descent (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hc : ¬ (3*z-2).Prime) (hw : upperWindow n z) :
    Earlier n := by
  have hn := h.six_eq
  exact ⟨3*z-2,by omega,by omega,hc,by omega,by omega,by
    rw [←a_eq,←a_eq,show 3*z-2-1=3*z-3 by omega]
    exact (h.odd_without_quotient hp hz hu hf).mpr hw⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_without_quotient
#print axioms A211384Rounding.LastFall.FirstTilt.odd_window_descent
