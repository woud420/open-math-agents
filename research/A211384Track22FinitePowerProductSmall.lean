import A211384Track22FinitePowerProductEight

/-!
# The surviving alternative through excess two

The overlap multiplier must be one. In particular the values
at p−1 and p multiply exactly at their common multiple.
-/

namespace A211384Rounding.PowerLoss

variable {p h B Z J : ℕ}

theorem cube_one (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h ≤ 2)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hB : a (p^2)=a p*B) (hZ : a (p*(p+1))=a p*Z)
    (hj : a (p^2) = a (p^2-1)+J) :
    h=1 ∧ 16 ∣ a p ∧ 27 ∣ a p-1 ∧
    a (p*(p-1))=a p*a (p-1) ∧ 2*J=a p ∧
    4*Z=a p*(a p-1) ∧ 4*B+3*a p=a p^2+4 ∧ a (p^2-1)=(a p-2)*Z := by
  have hx := above hp.one_lt
  have hs' := (Nat.pow_le_pow_left hs 2).trans (show 2^2 ≤ a p by omega)
  have h₁ := cube_no_two hp (by omega) ht hu
  obtain ⟨hh,_,u,β,L,hu₀,he',h₂,hβ,hβ',_,hL,hB',hT,hJ⟩ :=
    cube_ceiling hp hl ht hs' hu hn hd hB hZ hj
  obtain ⟨_,_,_,_,hb,hv,_,hr⟩ := cube_prime_price hp hl ht hs' hu hn hd hB hZ hj
  have h₃ : h=1 := by omega
  subst h
  rw [show β=1 by omega] at hT
  obtain ⟨he,hJ',hz',hb'⟩ := one_prices (by omega) hJ hB' hT hr
  have hk := quot (p-1) (p*(p+1))
  rw [hZ,←Nat.mul_left_comm,show Q (p-1) (p*(p+1))=a p-2 by omega] at hk
  have hi : (p-1)*(p*(p+1))=p*(p^2-1) := by
    rw [Nat.mul_left_comm,Nat.mul_comm (p-1),←Nat.pow_two_sub_pow_two,one_pow]
  rw [hi,←quot p (p^2-1),cube_near hp hl ht hs' hu hn] at hk
  have hw := (Nat.eq_of_mul_eq_mul_left (positive hp.pos) hk).symm
  have hf := twenty_four_prev hp hl
  rw [hw] at hf
  have h₄ := divides (orbit_even_pred (prime_iff.mpr hp) (by omega))
  rw [show a 2=3 by decide] at h₄
  have h₅ := prime_step (prime_iff.mpr hp) (by omega)
  obtain ⟨h₆,h₇,h₈⟩ := one_divisibility (by omega) (by omega) he hz' hf
  have h₉ : u=1 := by
    by_contra! H
    have hu' : u=2 := by norm_num at h₂;omega
    rw [hu'] at hL
    exact h₈ hL
  exact ⟨rfl,h₆,h₇,by rwa [h₉,Nat.mul_one] at he',hJ',hz',hb',hw⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_one
