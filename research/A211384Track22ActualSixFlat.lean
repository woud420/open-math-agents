import A211384Track22ActualSixRise

/-!
# Using the factor four at the upper predecessor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.six_even (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1)) :
    2 ∣ Q 2 z ∧ 2 ∣ a (3*z-1) := by
  obtain ⟨he,hq,_,ha⟩ := h.six_extra hp hz hu
  have hv := divides (Nat.dvd_mul_right 3 z)
  rw [show a 3=4 by decide,ha,←quot] at hv
  have ht := (h.last_odd hp hu.le).1
  have hx : 2 ∣ Q 2 z*a z := by omega
  have hd := (Nat.prime_two.dvd_mul.mp hx).resolve_right ht
  have hh := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hg := divides (show 4 ∣ 2*(3*z-1) by omega)
  rw [show a 4=6 by decide,←quot,he] at hg
  have hh' : 2 ∣ (Q 2 z+1)*a (3*z-1) := by omega
  exact ⟨hd,(Nat.prime_two.dvd_mul.mp hh').resolve_left (by omega)⟩

theorem FirstTilt.six_short (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1)) :
    Q 2 z+1 < a z ∧ ∃ r, r%6=4 ∧ 4 ≤ r ∧ a (3*z-1)+4*a z=a (3*z)+r ∧
      a n-a (n-2)+(Q 2 z+1)*r=4*a z := by
  obtain ⟨r,hr,he,hh⟩ := h.six_slack hp hz hu
  have ha := (h.six_even hp hz hu).2
  have hv := (h.six_extra hp hz hu).2.2.2
  have hl := h.six_residue hp hz hu hr
  have ht : r%6=4 := by omega
  have := Nat.mul_le_mul_left (Q 2 z+1) (show 4 ≤ r by omega)
  exact ⟨by omega,r,ht,by omega,hr,he⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_even
#print axioms A211384Rounding.LastFall.FirstTilt.six_short
