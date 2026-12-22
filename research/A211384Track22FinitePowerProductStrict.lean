import A211384Track22FinitePowerProductGap

/-!
# A narrow interval for each sufficiently large divisor

Write cj=p−1. Both endpoints of [p³−p,p³−1] are multiples
of c. If a(j)>h the increase is less than a(j p(p+1)).
Consequently Q_c is nonincreasing on [j p(p+1),j Φ].
-/

namespace A211384Rounding.PowerLoss

variable {p h c j i r L R : ℕ}

theorem lower_row_cost (hp : p.Prime)
    (hu : a (p^3) = a (p^3-1)+1) (hc : c*j=p-1) :
    a j*a (p^2) ≤ a (j*p^2) := by
  have hj := (show j ∣ p-1 by rw [←hc];exact Nat.dvd_mul_left ..)
  have h₁ := (power_coprime hp hu (by decide : 2 ≤ 3)).of_dvd_right (divides hj)
  have h₂ := h₁.symm.mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right j (p^2))) (divides (Nat.dvd_mul_left (p^2) j))
  exact Nat.le_of_dvd (positive (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hj (Nat.sub_pos_of_lt hp.one_lt)) (Nat.pow_pos hp.pos))) h₂

theorem cube_band_width (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hc : c*j=p-1) (hj : h < a j)
    (hL : L=j*(p*(p+1))) (hR : R=j*cyclo p) :
    a (c*R) ≤ a (c*L)+a L := by
  obtain ⟨_,h₁,h₂,_⟩ := cube_scaled_rows hp hl hc
  rw [←hL] at h₁
  rw [←hR] at h₂
  have h₃ := cube_near hp hl ht hs hu hn
  have h₄ := (unit_power_gap hp (by omega) hu (by decide : 1 ≤ 2)
    (by decide)).resolve_right (by decide)
  have h₅ : p^2 < p*(p+1) := by rw [sq,Nat.mul_succ];omega
  have h₆ := (Nat.mul_le_mul_right (a (p^2)) (show h+1 ≤ a j by omega)).trans
    ((lower_row_cost hp hu hc).trans (term_mono (Nat.mul_le_mul_left j h₅.le)))
  rw [←hL,Nat.succ_mul] at h₆
  have h₇ : a (p^3)=(a p+h)*a (p^2) := by rw [←ht,quot,←pow_succ']
  rw [Nat.add_mul] at h₇
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub] at h₄
  rw [h₁,h₂,←pow_succ',show 2+1=3 by rfl,←quot,h₃]
  omega

theorem scaled_quotient_dvd (hc : c*j=r) (hi : 0 < i) :
    Q c (j*i) ∣ Q r i := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hi)
  refine ⟨Q j i,?_⟩
  rw [quot,Nat.mul_assoc _ _ _,Nat.mul_comm (a i),quot,quot,←Nat.mul_assoc,hc]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_band_width
