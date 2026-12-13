import A211384ABCPhiMaximum

/-!
# Full jumps below cubic unit steps

The Pell identity determines all four terms at and immediately
before the square and the cube. The third cyclotomic index
cannot then give a unit step, by reduction modulo three.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


theorem full_jump :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2)=a (p^2-1)+a p →
      let X := a p
      let Y := a (p-1)
      a (p^2)=X*(4*Y+1) ∧ a (p^2-1)=4*X*Y ∧
      a (p^3)=X*(4*Y+1)^2 ∧ a (p^3-1)=Y*(4*Y+3)^2 := by
  filter_upwards [cube_bounds,eventually_ge_atTop 5,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (1000*L 2)),
    A211384Wide.L_atTop.eventually (eventually_ge_atTop
      (2*(heightThreshold (1/1000):ℝ)))] with p h hp₅ hl ht hp hu hm hw X Y
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  have hX := pos _ hp.pos
  have h₂ := pos _ (pow_pos hp.pos 2)
  have hd : p-1∣p^3-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3)
  have hd₂ : p^2∣p^3 := pow_dvd_pow _ (by decide)
  have hS := term_dvd (show p-1∣p^2-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2))
  obtain ⟨K,hK⟩ := term_dvd (dvd_pow_self p (by decide : 2≠0))
  obtain ⟨N,hN⟩ := term_dvd hd₂
  obtain ⟨V,hV⟩ := term_dvd hd
  have hk : a p≤K := by
    apply Nat.le_of_mul_le_mul_left _ hX
    rw [←sq,←hK]
    exact square_floor hp (by omega)
  have hn : a p≤N := by
    apply Nat.le_of_mul_le_mul_left _ h₂
    rw [←hN,mul_comm,pow_succ p 2]
    exact product_lower hu (pow_pos hp.pos _) hd₂ hp (by omega) hd
  rw [hK,mul_assoc] at hN
  have h₀ := hp₅.trans (show p≤a p from increasing.id_le p)
  change 2*(heightThreshold (1/1000):ℝ)≤L (a p) at ht
  obtain ⟨_,hr,hv,hs,_⟩ := h hp hu hm _ _ hN hV
  obtain ⟨rflK,rflN,h₁,h₃⟩ := maximum hx h₀ hk hn hS (hK.symm.trans hw)
    (hN.symm.trans (hu.trans (congrArg (·+1) hV))) hl (by linarith only [ht]) hr hs hv
  rw [rflK] at hK
  rw [rflK,rflN,←sq] at hN
  rw [h₃] at hV
  exact ⟨hK,h₁,hN,hV⟩

theorem below_unit_phi :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2+p+1)=a (p^2+p)+1 → a (p^2)<a (p^2-1)+a p := by
  filter_upwards [full_jump,small_phi,eventually_ge_atTop 5] with p h f hp₅ hp hu hm he
  apply lt_of_le_of_ne (square_width hp (by omega))
  intro hw
  have h₀ := (h hp hu hm hw).2.2.1
  have h₁ : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega);omega))
  have h₂ : 3∣a (p^2+p) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p^2+p by rw [sq,←Nat.mul_succ];exact Nat.even_mul_succ_self p |>.two_dvd))
  have hx := pos _ hp.pos
  have h₃ := f hp hu hm
  dsimp only at h₃
  simp only [he,Nat.add_sub_cancel_left,one_pow] at h₃
  obtain ⟨b,Z,_,hz,⟨hy,_,ha⟩|⟨h₄,_⟩⟩ := h₃ hx
  · have h₄ := OMA.A211384.prime_increment _ (by omega) hp
    have h₅ := (Nat.prime_three.dvd_mul.mp (hz ▸ h₂ : 3∣a p*Z)).resolve_left (by omega)
    rw [one_mul] at hy
    rw [hz,hy,h₀,mul_left_comm,←mul_add_one] at ha
    have h₆ := Nat.eq_of_mul_eq_mul_left hx ha
    have h₇ : Z=16*a (p-1)+8 := by
      apply Nat.eq_of_mul_eq_mul_left (pos _ (by omega : 0<p-1))
      nlinarith only [h₆]
    omega
  omega

#print axioms below_unit_phi
end A211384Bridge.Phi
