import A211384ABCPhiCases

/-!
# Small increments at the third cyclotomic index

In the second exceptional shape 3∣D since 3 divides a(p²+p).
In the first, D divides both Y and a(p²+p)/X.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

theorem small_phi :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      let X := a p
      let Y := a (p-1)
      let D := a (p^2+p+1)-a (p^2+p)
      D^1000≤X →
      ∃ b Z, a (p^3-1)=a (p^2+p+1)*b ∧ a (p^2+p)=X*Z ∧
      ((D*b=Y ∧ D∣Z ∧ a (p^3)=b*a (p^2+p)+X) ∨
       (3∣D ∧ D*b=4*Y+3 ∧ Z+D=4*Y*D ∧ a (p^3)=X*(4*Y+1)^2 ∧
         a (p^3-1)=Y*(4*Y+3)^2)) := by
  filter_upwards [cubes_only,eventually_ge_atTop 5,
    A211384Wide.L_atTop.eventually (eventually_ge_atTop (1000*L 2)),
    A211384Wide.L_atTop.eventually (eventually_ge_atTop
      (2*(heightThreshold (1/1000):ℝ)))] with p hc hp₅ hl ht hp hs hm X Y D hd
  have hA := (hc hp 3 (by decide) hs hm).2.1
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  have hy := pos (p-1) (by omega)
  have hX := pos _ hp.pos
  have h₁ : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega);omega))
  have h₂ : 3∣a (p^2+p) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p^2+p by rw [sq,←Nat.mul_succ];exact Nat.even_mul_succ_self p |>.two_dvd))
  obtain ⟨U,hU⟩ := term_dvd (dvd_pow_self p (by decide : 3≠0))
  obtain ⟨V,hV⟩ := term_dvd (show p-1∣p^3-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3))
  obtain ⟨Z,hZ⟩ := term_dvd (show p∣p^2+p by rw [sq];exact dvd_add (dvd_mul_right ..) dvd_rfl)
  obtain ⟨b,hb⟩ := term_dvd (show p^2+p+1∣p^3-1 by
    refine ⟨p-1,?_⟩
    rw [Nat.mul_sub,mul_one,show (p^2+p+1)*p=p^3+p^2+p by ring]
    omega)
  have hz : a p≤Z := by
    apply Nat.le_of_mul_le_mul_left _ hX
    rw [←sq,←hZ]
    exact (square_floor hp (by omega)).trans (increasing.monotone (by omega))
  change 2*(heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have hD : 0<D := Nat.sub_pos_of_lt (increasing (by omega))
  have hΦ : a (p^2+p+1)=a (p^2+p)+D := (Nat.add_sub_of_le (increasing (by omega)).le).symm
  have hx₀ := hp₅.trans (show p≤a p from increasing.id_le p)
  refine ⟨b,Z,hb,hZ,?_⟩
  rcases classify hx hx₀ hl (by linarith only [ht]) hA hU hV hs
    (by rw [hb,hΦ,hZ]) hz hD hd with h | ⟨h₃,h₄,h₅,h₆⟩
  · left
    have hb₀ := Nat.pos_of_mul_pos_left (show 0<D*b by omega)
    have h₇ : D*V=a p*Z+D := by
      apply Nat.eq_of_mul_eq_mul_right hb₀
      rw [mul_right_comm, h,←hV,hb,hΦ,hZ]
    have h₈ : (a p).Coprime D := (disjoint_terms hs (dvd_pow_self p (by decide : 3≠0))
      (show p-1∣p^3-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3))).of_dvd_right
      ⟨b,h.symm⟩
    have h₉ : D∣a p*Z := (Nat.dvd_add_left dvd_rfl).mp (h₇ ▸ dvd_mul_right ..)
    refine ⟨h,h₈.symm.dvd_of_dvd_mul_left h₉,?_⟩
    rw [hs,hb,hΦ,add_mul,h,mul_comm _ b]
    dsimp [X]
    omega
  right
  have h₇ : 3∣Z := (Nat.prime_three.dvd_mul.mp (show 3∣a p*Z by rw [←hZ]; exact h₂)).resolve_left
    (by omega)
  have h₈ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁ 4) D
  refine ⟨by omega,h₃,h₄,?_,?_⟩
  · rw [hU,h₅]
  rw [hV,h₆]

#print axioms small_phi
end A211384Bridge.Phi
