import A211384Track22FinitePowerProductUpper

/-!
# The other neighbor p+1

Write W=a(p+1). The two terms at (p+1)p and (p+1)(p−1)
give W | (h+1) Z as well as W | X Z. For a prime X we
can cancel the entire coefficient.
-/

namespace A211384Rounding.PowerLoss

variable {p h B Z J : ℕ}

theorem neighbor_price (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hZ : a (p*(p+1))=a p*Z) :
    a (p+1) ∣ (h+1)*Z ∧
    a (p+1) ∣ (a p).gcd (h+1)*Z ∧
    ((a p).Prime → a (p+1) ∣ Z) := by
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨_,_,_,_,hb,hv,_⟩ := cube_prime_price hp hl ht hs hu hn hd hB hZ hJ
  have he := cube_near hp hl ht hs hu hn
  have h₁ := divides (Nat.dvd_mul_left (p+1) p)
  rw [hZ] at h₁
  have h₂ := divides (show p+1 ∣ p^2-1 by
    rw [←one_pow 2,Nat.pow_two_sub_pow_two];exact Nat.dvd_mul_right ..)
  have h₃ := quot (p-1) (p*(p+1))
  rw [hZ,←Nat.mul_left_comm] at h₃
  have hi : (p-1)*(p*(p+1))=p*(p^2-1) := by
    rw [Nat.mul_left_comm,Nat.mul_comm (p-1),←Nat.pow_two_sub_pow_two,one_pow]
  rw [hi,← quot p (p^2-1),he] at h₃
  have h₄ := Nat.eq_of_mul_eq_mul_left (positive hp.pos) h₃
  have h₅ : a (p+1) ∣ (h+1)*Z := by
    rw [show a p=Q (p-1) (p*(p+1))+(h+1) by omega,Nat.add_mul,h₄] at h₁
    exact (Nat.dvd_add_iff_right h₂).mpr h₁
  have h₆ := Nat.dvd_gcd h₁ h₅
  rw [Nat.gcd_mul_right] at h₆
  refine ⟨h₅,h₆,?_⟩
  intro hx
  have := above hp.one_lt
  have hh : h+1 < a p := by nlinarith
  have hc := hx.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hh)
  rwa [hc.gcd_eq_one,Nat.one_mul] at h₆

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.neighbor_price
