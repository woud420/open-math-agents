import A211384DilationPrimeTail

/-!
# Three independent prime-power exclusions at an arbitrary pair of indices
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y z i q j c n : ℕ}

theorem obstruction_power {A B X P : ℕ}
    (h₀ : P<X.gcd A) (h₁ : P<X.gcd B)
    (h₂ : 0<A-B) (h₃ : A-B≤P) (hp : q.Prime) (hx : X=q^j) : False := by
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hp).mp
    ((Nat.gcd_dvd_left X A).trans (dvd_of_eq hx))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hp).mp
    ((Nat.gcd_dvd_left X B).trans (dvd_of_eq hx))
  rcases le_total u v with h|h
  · have h₄ : X.gcd A ∣ X.gcd B := by rw [hu,hv]; exact pow_dvd_pow _ h
    exact h₀.not_ge ((Nat.le_of_dvd h₂ (Nat.dvd_sub
      (Nat.gcd_dvd_right ..) (h₄.trans (Nat.gcd_dvd_right ..)))).trans h₃)
  have h₄ : X.gcd B ∣ X.gcd A := by rw [hu,hv]; exact pow_dvd_pow _ h
  exact h₁.not_ge ((Nat.le_of_dvd h₂ (Nat.dvd_sub
    (h₄.trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_right ..))).trans h₃)

theorem LightPair.no_power_predecessors (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (hq : q.Prime) (j : ℕ) :
    a (x-1)≠q^j ∧ a (y-1)≠q^j := by
  obtain ⟨_,h₀,h₁,h₂⟩ := h.rectangle_gcd ho hg
  have h₃ := incrementAt_pos (show 0<x by have := h.left;omega)
  have h₄ := incrementAt_pos (show 0<y by have := h.right;omega)
  refine ⟨fun hh => obstruction_power h₀ h₂ h₄ (Nat.le_mul_of_pos_left _ h₃) hq hh,?_⟩
  rw [Nat.gcd_comm] at h₁ h₂
  exact fun hh => obstruction_power h₁ h₂ h₃ (Nat.le_mul_of_pos_right _ h₄) hq hh

theorem LightPair.no_prime_predecessor (h : LightPair x y) (ho : y≤x)
    (hy : 5≤y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a x=q^j) : ¬(y-1).Prime := by
  intro hp
  have hp' : a x=q^j*1 := by rw [mul_one,ha]
  have h₀ := h.prime_growth ho (by omega : 3≤y-1) (by omega) hg (.inl rfl) hq hp' hp
  have h₁ : y-1-1 ≤ a (y-1-1) := increasing.id_le _
  have h₂ := incrementAt_pos (show 0<x by omega)
  have h₃ := Nat.mul_le_mul_right (a (y-1-1)) (Nat.le_mul_of_pos_left (incrementAt y) h₂)
  have h₄ := OMA.A211384.prime_increment (y-1) (by omega) hp
  have h₅ := Nat.mul_le_mul (show 1 ≤ incrementAt y-1 by omega)
    (show 2≤a (y-1-1)-1 by omega)
  have h₆ := increasing (show y-1<y by omega)
  rw [one_mul,Nat.sub_mul,Nat.mul_sub,one_mul,mul_one] at h₅
  rw [one_mul] at h₀
  have h₇ : a (y-1)+incrementAt y=a y := Nat.add_sub_of_le h₆.le
  omega

theorem power_predecessor_descent (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hq : q.Prime) (hcheck : a (x-1)=q^j ∨ a (y-1)=q^j ∨
      (a x=q^j ∧ (y-1).Prime)) : Bad y ∧ Earlier n := by
  have h₀ := increasing (show y-1<y by omega)
  have h₁ : incrementAt y ≤ 1 := by
    by_contra! hg
    have h₂ := incrementAt_pos (show 0<x by omega)
    have h : LightPair x y := ⟨by omega,by omega,hg.trans_le
      (Nat.le_mul_of_pos_left _ h₂),
      (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    obtain ⟨h₃,h₄⟩ := h.no_power_predecessors ho hg hq j
    rcases hcheck with h'|h'|⟨ha,hp⟩
    · exact h₃ h'
    · exact h₄ h'
    exact h.no_prime_predecessor ho (by omega) hg hq ha hp
  have h₂ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₃ : y<x*y := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  exact ⟨h₂,y,h₃.trans_le hxy,h₂⟩

end A211384Global
#print axioms A211384Global.LightPair.no_power_predecessors
#print axioms A211384Global.LightPair.no_prime_predecessor
#print axioms A211384Global.power_predecessor_descent
