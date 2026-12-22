import A211384Track22FinitePowerProductSharp

/-!
# A cubic ceiling at a prime cyclotomic factor

Assume the last multiplier of the cube is X+h with h²≤X.
If p²+p+1 is prime, then h>0 and h(h+1)a(p²)<X³.
The multiplier u at p(p−1) satisfies u≤h²+1.
-/

namespace A211384Rounding.PowerLoss

variable {p h B Z J u β : ℕ}

theorem cube_ceiling (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hB : a (p^2)=a p*B) (hZ : a (p*(p+1))=a p*Z)
    (hj : a (p^2) = a (p^2-1)+J) :
    0 < h ∧ h*(h+1)*a (p^2) < a p^3 ∧
    ∃ u β L, 0 < u ∧ a (p*(p-1))=a p*a (p-1)*u ∧ u ≤ h^2+1 ∧
      1 ≤ β ∧ β ≤ h ∧ u ∣ h*β+1 ∧ u ∣ L ∧
      B=J+(a p-1)*L ∧ Z-B=β+(h+1)*L ∧ J=h*(Z-B)+1 := by
  have hx := above hp.one_lt
  have h₁ := cube_prime_price hp hl ht hs hu hn hd hB hZ hj
  obtain ⟨hz,hj',hl',hh,_,_,he,hb⟩ := h₁
  obtain ⟨u,hu₀,he',hd',_⟩ := near_overlap hp hl ht hs hu hn hB hj
  have hf : (a p-1)*u ∣ a p*B-J := by
    have hk := divides (Nat.mul_dvd_mul_left p (prime_power_minus hp.one_lt 2))
    rw [←quot p (p^2-1),cube_near hp hl ht hs hu hn,he',Nat.mul_assoc] at hk
    have hw := (Nat.mul_dvd_mul_iff_left (positive hp.pos)).mp hk
    rw [←hB,show a (p^2)-J=a (p^2-1) by omega,
        prime_step (prime_iff.mpr hp) (by omega),Nat.add_sub_cancel]
    exact hw
  have h₄ := power_residue hp (by omega) hu hj
  rw [ht] at h₄
  have hs' : h+1 < a p := by nlinarith
  obtain ⟨β,hβ,hβ',hg⟩ := excess_residue (by omega) hj' hl' hh hs' h₄
  have hA := single_chain hp (by omega) hu (show 1+1 ≤ 3 by decide)
  rw [pow_one,pow_one,show 1+1=2 by rfl,hB] at hA
  have h₂ := Nat.le_of_mul_le_mul_left hA (positive hp.pos)
  obtain ⟨h₃,h₅,L,hL,hL',hL₀⟩ := price_factor (by omega) hs' (by omega) hl' he hb hg hd' hf
  have h₆ := Nat.le_of_dvd (by omega : 0<h*β+1) h₃
  have h₇ := Nat.mul_le_mul_left h hβ'
  rw [←sq] at h₇
  refine ⟨hh,?_,u,β,L,hu₀,he',by omega,hβ,hβ',h₃,hL₀,hL,hL',he.symm⟩
  rw [hB,Nat.mul_left_comm,pow_succ',sq]
  exact Nat.mul_lt_mul_of_pos_left h₅ (positive hp.pos)

theorem cube_prime_descent (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hd : (cyclo p).Prime)
    (hf : a p^3 ≤ h*(h+1)*a (p^2) ∨ a p*a (p-1)*(h^2+1)<a (p*(p-1))) :
    Earlier (p^3) := by
  by_contra hn
  have h₁ := prime_step (prime_iff.mpr hd) (by unfold cyclo;rw [Nat.mul_succ];omega)
  rw [show cyclo p-1=p*(p+1) by simp [cyclo]] at h₁
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨_,hg,u,_,_,_,he,hu',_⟩ := cube_ceiling hp hl ht hs hu hn h₁ hB hZ hJ
  have := Nat.mul_le_mul_left (a p*a (p-1)) hu'
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_prime_descent
