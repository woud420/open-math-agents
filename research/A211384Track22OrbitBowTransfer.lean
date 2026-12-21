import A211384Track22OrbitBowRemainder

/-!
# A remainder of one forces the change at the next even index to divide the preceding term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_skip {X P L U : Nat} (hx : 1 < X) (hy : X < P)
    (hs : L*X=U*P+1) (hh : L-U ≤ U/X*(P-X)+1) :
    P-X ∣ X-1 ∧ P-X ∣ P-1 ∧ L-U=U/X*(P-X)+1 ∧
      (U%X)*(P-X)=X-1 := by
  obtain ⟨h,m,h₁,h₂,h₃,_,h₄,h₅,h₆,h₇⟩ := orbit_bow_remainder hx hy hs
  have h₈ := h₇.mp (show h=1 by omega)
  rw [show h=1 by omega,Nat.one_mul] at h₄
  have h₉ := Nat.mod_add_div U X
  rw [Nat.mul_comm X] at h₉
  refine ⟨h₈,?_,by omega,?_⟩
  · rw [show P-1=(X-1)+(P-X) by omega]
    exact Nat.dvd_add h₈ (Nat.dvd_refl _)
  rw [show U%X=m by omega]
  omega

theorem orbit_bow_previous (hd : 3 ≤ d) {L U : Nat}
    (hs : L*a d=U*a (d+1)+1)
    (hh : L-U ≤ U/a d*(a (d+1)-a d)+1)
    (hb : b ∣ a (d-1)) (he : b ∣ a (d+1)-a d)
    (hl : modulus d ≤ b) :
    a d=a (d-1)+1 := by
  have ha := above (by omega : 1 < d)
  have hv := (orbit_bow_skip (by omega) (increases d) hs hh).1
  have h₁ := Nat.dvd_sub (Nat.dvd_trans he hv) hb
  have h₂ := gap (Nat.sub_le d 1)
  have h₃ := step_le hd
  by_cases h₄ : a (d-1)+1 < a d
  · have := Nat.le_of_dvd (by omega : 0 < a d-1-a (d-1)) h₁
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_skip
#print axioms A211384Rounding.orbit_bow_previous
