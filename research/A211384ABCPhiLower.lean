import A211384ABCPhiGap

/-!
# Lower bound for the increment at the square below a cubic unit step

The smaller of the two cases in short_cube would put a(p)² into
a(p³). The radical bounds on a(p) and a(p³)/a(p) exclude this.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


theorem cube_bounds :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      ∀ U V, a (p^3)=a p*U → a (p^3-1)=a (p-1)*V →
      (¬a p∣U) ∧ 20*L (radical U)≤11*L (a p) ∧
      20*L (radical V)≤11*L (a p) ∧ 33*L U≤67*L (a p) ∧
      a (p^3)^33<a p^100 := by
  filter_upwards [cubes_only,eventually_ge_atTop 5,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (300*L 2)),
    A211384Wide.L_atTop.eventually (eventually_ge_atTop
      (heightThreshold (1/1000):ℝ))] with p hc hp₅ hl ht hp hs hm U V hU hV
  have hA := (hc hp 3 (by decide) hs hm).2.1
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  have hy := pos (p-1) (by omega)
  have hX := pos _ hp.pos
  have ha := pos _ (pow_pos hp.pos 3)
  have h₀ := lmono hX (increasing.monotone (show p≤p^3 from Nat.le_self_pow (by decide) _))
  have h₁ := (fourth_case hx hy hU hV hs (power_lower hp (by omega) hs)
    (le_trans ht h₀) hm).2.1
  obtain ⟨h₂,h₃,h₄,_⟩ := size_rad hx hy hl hA hU hV hs
  refine ⟨?_,h₂,h₃,h₄,?_⟩
  · intro h
    have hu := Nat.pos_of_mul_pos_left (show 0<a p*U by omega)
    linarith only [h₁,h₂,rad_mono hu h,lpos (show 1<a p by omega)]
  apply lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
  rw [←pow_mul,←pow_mul]
  exact hA.1

theorem cube_increment :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^3)=a (p^3-p)+a p → a p^32<(a (p^2)-a (p^2-1))^33 := by
  filter_upwards [cube_bounds,eventually_ge_atTop 5] with p h hp₅ hp hu hm hw
  obtain ⟨U,hU⟩ := term_dvd (dvd_pow_self p (by decide : 3≠0))
  obtain ⟨V,hV⟩ := term_dvd (show p-1∣p^3-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3))
  obtain ⟨h₀,_,_,_,h₁⟩ := h hp hu hm U V hU hV
  have hx := pos _ hp.pos
  rcases short_cube hp (by omega) hu hw with ⟨h₂,_⟩|h₂
  · rw [hU] at h₂
    exact False.elim (h₀ ((Nat.eq_of_mul_eq_mul_left hx h₂).symm ▸
      term_dvd (dvd_pow_self p (by decide : 2≠0))))
  have h₃ := Nat.pow_le_pow_left ((Nat.pow_le_pow_left (square_floor hp (by omega)) 2).trans h₂) 33
  rw [←pow_mul,←pow_mul,mul_pow,show 2*2*33=100+32 by decide,pow_add] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right h₁
    (pow_pos (Nat.sub_pos_of_lt (increasing (show p^2-1<p^2 by
      have := pow_pos hp.pos 2;omega))) 33)
  exact lt_of_mul_lt_mul_left' (h₃.trans_lt h₄)

#print axioms cube_increment
end A211384Bridge.Phi
