import A211384Track22FinitePowerCubeRoot

/-!
# Exponent improvement at prime and small-jump Φ

For example a first cube exception with Φ prime and X prime
requires 2z ≥ 3m+3. Here a(p²)=X^(m+1) and a(p³)=X^z.
-/

namespace A211384Rounding.PowerLoss

variable {p r s m k Z g D : ℕ}

theorem cube_exponents (hp : p.Prime) (hp₇ : 7 ≤ p) (hr : r.Prime)
    (hs : a (p^3) = r^s) (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hj : a (cyclo p) = a (p*(p+1))+D) :
    ∃ m g z : ℕ, 2 ≤ m ∧ 1 < g ∧ g ∣ a p ∧
      a (p^2) = g*a p^m ∧ a (p^2-1) = g*(a p^m-1) ∧ a (p^3) = a p^z ∧
      m+2 ≤ z ∧ (D ≤ g → 3*m+2 ≤ 2*z ∧ (g = a p → 3*m+3 ≤ 2*z)) := by
  obtain ⟨m,k,g,Z,b,t,hm,hk,hg,hd,ha,h₀,hz,_,hZ,hb,_,ht,he,_,hw⟩ :=
    cube_parameters hp hp₇ hr hs hu hn hj
  have hx := hp.one_lt.trans (above hp.one_lt)
  refine ⟨m,g,m+k+1,hm,hg,hd,ha,h₀,hz,by omega,?_⟩
  intro hj'
  by_cases hl : k < m
  · obtain ⟨u,h₁,h₂,h₃,_⟩ := hw hl
    have h₄ := lt_of_not_ge fun h => hj'.not_gt
      (cube_price hx hg hd hb (Nat.pow_pos (positive hp.pos)) h₁ h₂ hZ h₃ he ht h)
    rw [←pow_mul,←pow_succ'] at h₄
    have h₅ := (Nat.le_mul_of_pos_left (a p^m) (by omega : 0 < g)).trans_lt h₄
    have h₆ := (Nat.pow_lt_pow_iff_right hx).mp h₅
    refine ⟨by omega,?_⟩
    intro hh
    rw [hh,←pow_succ'] at h₄
    have := (Nat.pow_lt_pow_iff_right hx).mp h₄
    omega
  · omega

theorem prime_cyclo_exponents (hp : p.Prime) (hp₇ : 7 ≤ p) (hr : r.Prime)
    (hs : a (p^3) = r^s) (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hj : (cyclo p).Prime) (hx : (a p).Prime) :
    ∃ v z : ℕ, 3 ≤ v ∧ a (p^2) = a p^v ∧ a (p^3) = a p^z ∧ 3*v ≤ 2*z := by
  have hj₁ := prime_step (prime_iff.mpr hj)
    (by unfold cyclo;rw [Nat.mul_succ];omega)
  rw [show cyclo p-1=p*(p+1) by simp [cyclo]] at hj₁
  obtain ⟨m,g,z,hm,hg,hd,ha,_,hz,_,hc⟩ := cube_exponents hp hp₇ hr hs hu hn hj₁
  have h := (Nat.dvd_prime hx).mp hd
  have hh : g = a p := h.resolve_left (by omega)
  have hl := (hc hg.le).2 hh
  exact ⟨m+1,z,by omega,by rw [ha,hh,pow_succ'],hz,by omega⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.prime_cyclo_exponents
