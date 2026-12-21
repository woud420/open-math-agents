import A211384Track22OrbitDirectCommon

/-!
# The entire earlier increment can be recovered from the quotient at the candidate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_residue {X F E K C L : Nat}
    (hx : X=K*F+C) (hs : E ∣ X*L-1) (hl : 0 < L) (hf : 0 < F)
    (hk : 0 < K) (hc : C ≤ K) :
    Nat.Coprime L E ∧
    Nat.gcd E ((K-C)*L+1)=Nat.gcd E (K*(F+1)) := by
  have h₀ := Nat.mul_pos hk hf
  have h₁ := Nat.mul_pos (by omega : 0 < X) hl
  have h₂ := Nat.mul_le_mul_right L hc
  have h₃ := Nat.le_mul_of_pos_right (K*F) hl
  have h₄ : (K-C)*L+1+(X*L-1)=K*(F+1)*L := by
    rw [hx,Nat.add_mul,Nat.sub_mul,Nat.mul_succ,Nat.add_mul]
    omega
  have h₅ : Nat.Coprime L E := by
    have hv := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left L E) X
    have ht := Nat.dvd_trans (Nat.gcd_dvd_right L E) hs
    have := Nat.dvd_sub hv ht
    rw [show X*L-(X*L-1)=1 by omega] at this
    exact Nat.eq_one_of_dvd_one this
  refine ⟨h₅,Nat.dvd_antisymm ?_ ?_⟩
  · have ht := Nat.gcd_dvd_left E ((K-C)*L+1)
    have hv := Nat.dvd_add (Nat.gcd_dvd_right ..) (Nat.dvd_trans ht hs)
    rw [h₄] at hv
    exact Nat.dvd_gcd ht ((coprime_sub ht h₅.symm).dvd_of_dvd_mul_right hv)
  have ht := Nat.gcd_dvd_left E (K*(F+1))
  have hv := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right E (K*(F+1))) L
  rw [←h₄] at hv
  exact Nat.dvd_gcd ht ((Nat.dvd_add_iff_left (Nat.dvd_trans ht hs)).mpr hv)

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_residue
