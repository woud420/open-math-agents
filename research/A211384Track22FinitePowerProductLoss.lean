import A211384Track22FinitePowerProductThrice

/-!
# Descent from the right neighbor

With Φ prime, a first cube exception in the interval forces
X+δ ≤ (δ+1)(βδ−h(β−1)), with 1≤β≤h<δ. The weaker
bound X+δ ≤ (δ+1)h(δ+1−h) uses no unknown parameter.
-/

namespace A211384Rounding.PowerLoss

variable {p h B Z J δ : ℕ}

theorem cube_neighbor_bill (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hw : a (p+1)=a p+δ) :
    h < δ ∧ a (p+1) ≤ (δ+1)*(h*(δ+1-h)) ∧
    ∃ β, 1 ≤ β ∧ β ≤ h ∧ a (p+1) ∣ (δ+1)*(β*δ-h*(β-1)) ∧
      a (p+1) ≤ (δ+1)*(β*δ-h*(β-1)) := by
  have hx := hp.one_lt.trans (above hp.one_lt)
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨hz,hj,hl',hh,_,_,he,hb⟩ := cube_prime_price hp hl ht hs hu hn hd hB hZ hJ
  have h₁ := (neighbor_price hp hl ht hs hu hn hd hZ).1
  have h₂ := strict_index (show p<p+1 by omega)
  have h₃ : B+(Z-B)=Z := by omega
  have h₄ := (neighbor_larger hx hw (by omega) hl' he h₃ hb h₁).1
  have h₅ := power_residue hp (by omega) hu hJ
  rw [ht] at h₅
  have := above hp.one_lt
  have hs' : h+1 < a p := by nlinarith
  obtain ⟨β,hβ,hβ',hg⟩ := excess_residue (by omega) hj hl' hh hs' h₅
  have h₆ := dvd_mul_of_dvd_right h₁ (h*(h+1))
  rw [neighbor_poly hx hβ he h₃ hg hb] at h₆
  obtain ⟨h₇,h₈⟩ := neighbor_large_error hx hw hβ h₄ h₆
  refine ⟨h₄,h₈.trans (Nat.mul_le_mul_left _ ?_),β,hβ,hβ',h₇,h₈⟩
  have h₉ := Nat.mul_le_mul_right (δ-h) hβ'
  have h₁₀ := Nat.mul_le_mul_left β h₄.le
  have h₁₁ := Nat.mul_le_mul_left h h₄.le
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm β h] at h₉
  rw [Nat.mul_comm β h] at h₁₀
  rw [Nat.mul_sub h β,Nat.mul_one,Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  omega

theorem cube_right_descent (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hd : (cyclo p).Prime)
    (hw : a (p+1)=a p+δ)
    (hb : (δ+1)*(h*(δ+1-h)) < a (p+1)) : Earlier (p^3) := by
  by_contra hn
  have h₁ := prime_step (prime_iff.mpr hd) (by unfold cyclo;rw [Nat.mul_succ];omega)
  rw [show cyclo p-1=p*(p+1) by simp [cyclo]] at h₁
  exact hb.not_ge (cube_neighbor_bill hp hl ht hs hu hn h₁ hw).2.1

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_right_descent
