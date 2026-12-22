import A211384Track22FinitePowerProductHigher

/-!
# The overlap divides the jump throughout the interval

Write a(p(p−1))=X(X−1)u. The two products at (p−1)p²
and p(p²−1) give u | B and u | J, with a(p²)=XB.
-/

namespace A211384Rounding.PowerLoss

variable {p h B Z J u : ℕ}

theorem near_prev (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) :
    a ((p-1)*p^2) = a (p-1)*a (p^2) := by
  have hx := above hp.one_lt
  have hc := power_coprime hp hu (show 2 ≤ 3 by decide)
  obtain ⟨v,hv⟩ := hc.symm.mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right (p-1) (p^2))) (divides (Nat.dvd_mul_left (p^2) (p-1)))
  have h₁ := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p-1<p by omega) (Nat.pow_pos hp.pos (n:=2)))
  have h₂ : a (p-1)=a p-1 := by rw [prime_step (prime_iff.mpr hp) (by omega),Nat.add_sub_cancel]
  rw [hv,Nat.mul_right_comm,←quot p,ht,h₂] at h₁
  have h₃ := Nat.lt_of_mul_lt_mul_right h₁
  have h₄ := positive (Nat.mul_pos (show 0 < p-1 by omega) (Nat.pow_pos hp.pos (n:=2)))
  rw [hv] at h₄
  have h₅ := Nat.pos_of_mul_pos_left h₄
  have h₆ : v < 2 := by
    by_contra! H
    have := Nat.mul_le_mul_left (a p-1) H
    have : h+1 < a p := by nlinarith
    omega
  rwa [show v=1 by omega,Nat.mul_one] at hv

theorem near_overlap (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hB : a (p^2)=a p*B) (hj : a (p^2) = a (p^2-1)+J) :
    ∃ u, 0 < u ∧ a (p*(p-1))=a p*a (p-1)*u ∧ u ∣ B ∧ u ∣ J := by
  have h₁ := near_prev hp hl ht hs hu
  have h₂ : a (p*(p^2-1))=a p*a (p^2-1) := by
    rw [←quot,cube_near hp hl ht hs hu hn]
  have h₃ : (a p).Coprime (a (p-1)) := by
    simpa only [pow_one] using power_coprime hp hu (by decide : 1 ≤ 3)
  obtain ⟨v,hv⟩ := h₃.mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right p (p-1))) (divides (Nat.dvd_mul_left (p-1) p))
  have hv₀ := positive (Nat.mul_pos hp.pos (by omega : 0 < p-1))
  rw [hv] at hv₀
  have hh := divides (Nat.mul_dvd_mul (dvd_pow_self p (by decide : 2 ≠ 0))
    (Nat.dvd_refl (p-1)))
  have hk := divides (Nat.mul_dvd_mul_left p (prime_power_minus hp.one_lt 2))
  rw [Nat.mul_comm (p^2),h₁,hv,Nat.mul_comm (a p),Nat.mul_assoc] at hh
  rw [h₂,hv,Nat.mul_assoc] at hk
  have he := (Nat.mul_dvd_mul_iff_left (positive (by omega : 0 < p-1))).mp hh
  have hf := (Nat.mul_dvd_mul_iff_left (positive hp.pos)).mp hk
  have hd := Nat.dvd_sub ((Nat.dvd_mul_left ..).trans he) ((Nat.dvd_mul_left ..).trans hf)
  rw [show a (p^2)-a (p^2-1)=J by omega] at hd
  rw [hB] at he
  exact ⟨v,Nat.pos_of_mul_pos_left hv₀,hv,(Nat.mul_dvd_mul_iff_left (positive hp.pos)).mp he,hd⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.near_overlap
