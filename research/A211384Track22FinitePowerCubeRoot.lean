import A211384Track22FinitePowerCubeAlignment

/-!
# An exponent bound using the actual jump at Φ

At a first unit step at p³ with a prime power value, write
a(p²)=gX^m, a(p³)=X^(m+k+1) where X=a(p).
Whenever the jump D at p²+p+1 is at most g, then m ≤ 2k,
strictly if g=X.
-/

namespace A211384Rounding.PowerLoss

variable {p r s m k Z g D : ℕ}

theorem cube_parameters (hp : p.Prime) (hp₇ : 7 ≤ p) (hr : r.Prime)
    (hs : a (p^3) = r^s) (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hj : a (cyclo p) = a (p*(p+1))+D) :
    ∃ m k g Z b t : ℕ, 2 ≤ m ∧ 1 ≤ k ∧ 1 < g ∧ g ∣ a p ∧
      a (p^2) = g*a p^m ∧ a (p^2-1) = g*(a p^m-1) ∧ a (p^3) = a p^(m+k+1) ∧
      a (p*(p+1)) = a p*Z ∧ g*a p^m < a p*Z ∧ 0 < b ∧ 0 < t ∧
      b*D+1 = a p*t ∧ b*Z+t = a p^m*a p^k ∧ a (p^3-1) = b*a (cyclo p) ∧
      (k < m → ∃ u', 0 < u' ∧ u' ≤ a p^k ∧ Z ∣ u'*(a p^m-1) ∧
          a (p^3-p) = a p*(u'*(a p^m-1))) := by
  obtain ⟨i,m,g,z,hi,hm,hg,hdiv,ha,hb,hz,hmin,_⟩ :=
    first_power hp hp₇ (by decide : 3 ≤ 3) hr hs hu hn
  rw [show i = 1 by omega,Nat.mul_one] at hmin
  obtain ⟨k,hk,hz'⟩ : ∃ k, 1 ≤ k ∧ z=m+k+1 := ⟨z-m-1,by omega,by omega⟩
  rw [hz'] at hz
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  have h₀ : a (p^2-1) = g*(a p^m-1) := by
    rw [Nat.mul_sub,Nat.mul_one,←ha,hb,Nat.add_sub_cancel]
  have h₁ : a (p^3) = a p*(a p^m*a p^k) := by rw [hz,pow_succ',pow_add]
  obtain ⟨b,t,h₃,h₄,h₅,h₆,h₇⟩ := cube_terms hp.one_lt h₁ hu hZ hj
  have hx := hp.one_lt.trans (above hp.one_lt)
  refine ⟨m,k,g,Z,b,t,hm,hk,hg,hdiv,ha,h₀,hz,hZ,?_,h₃,h₄,h₅,h₆,h₇,?_⟩
  · rw [←ha,←hZ]
    exact strict_index (by rw [sq,Nat.mul_succ];omega)
  · intro h
    exact cube_window hp.one_lt (one_lt_pow₀ hx (by omega : m ≠ 0))
      (Nat.pow_lt_pow_right hx h) h₁ h₀
      ((cop_prev (one_lt_pow₀ hx (by omega : m ≠ 0))).of_dvd_left
        (dvd_pow_self _ (by omega))) hZ

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_parameters
