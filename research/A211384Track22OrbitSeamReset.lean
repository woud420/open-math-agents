import A211384Track22OrbitSeamFlat

/-!
# A necessary earlier reset for the entire small discrepancy range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_reset (hx : x ≤ d) (hy : 0 < y) (ht : 1 < t)
    (he : 2*x=t*y) (hl : 2*d=t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (ha : a q=a y+1) (hb : b ∣ a x) (hc : b ∣ a y)
    (hf : Q 2 d*(a d-a x) < Q t q+1+b)
    (hg : Q t q+1 < Q 2 d*(a d-a x)+b) :
    a (2*x)=modulus (2*x) ∧ Q 2 x=Q 2 d ∧ Q t y=Q t q ∧
      Q 2 d*(a d-a x)=Q t q+1 ∧ b ∣ Nat.gcd (a x) (a y) := by
  have hh := orbit_seam_exact hx hl hs ha hb hc hf hg
  obtain ⟨h₁,h₂,h₃⟩ := orbit_seam_flat hx hy ht he hl hs ha hh
  refine ⟨?_,h₁,h₂,hh,Nat.dvd_gcd hb hc⟩
  have hi := lt_index ht hy
  have h₄ : 3 ≤ 2*x := by
    by_cases h : y=1
    · rw [h,Nat.mul_one] at he
      have h₀ : 2∣t := by omega
      have h₅ := Nat.dvd_mul_right_of_dvd h₀ q
      omega
    omega
  apply Nat.dvd_antisymm _ (modulus_dvd h₄)
  have hp := (part_spec (2*x) (2*x) (modulus (2*x))).mp (Nat.dvd_refl _)
  rw [h₃]
  exact Nat.lcm_dvd (hp x (by omega) (by omega) (Nat.dvd_mul_left ..))
    (hp y hy (by omega) (by rw [he];exact Nat.dvd_mul_left ..))

theorem orbit_seam_stiff (hx : x ≤ d) (hy : 0 < y) (ht : 1 < t)
    (he : 2*x=t*y) (hl : 2*d=t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (ha : a q=a y+1) (hm : a (2*x)≠modulus (2*x)) :
    Q t q+1+Nat.gcd (a x) (a y) ≤ Q 2 d*(a d-a x) ∨
      Q 2 d*(a d-a x)+Nat.gcd (a x) (a y) ≤ Q t q+1 := by
  by_cases hf : Q 2 d*(a d-a x) < Q t q+1+Nat.gcd (a x) (a y)
  · exact .inr (Nat.le_of_not_lt fun hg => hm
      (orbit_seam_reset hx hy ht he hl hs ha (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hf hg).1)
  exact .inl (Nat.le_of_not_lt hf)

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_reset
#print axioms A211384Rounding.orbit_seam_stiff
