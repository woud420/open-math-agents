import A211384ABCPhiFactor

/-!
# The p terms immediately below a cubic candidate

When the earlier cofactor is exact, a(p²+p) divides a(p³−p).
The latter is strictly below A, so there is just one possible
multiple if it is also a multiple of a(p−1)a(p²+p).
Without a coprimality condition the shortfall is instead a bounded
multiple of this earlier term.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8000

variable {p X Y H S R C : ℕ}

theorem step (hp : p.Prime) (hp₀ : 3≤p) (hx : X=a p) (hy : Y=a (p-1))
    (he : a (p^2+p)=X*H) (ha : a (p^3)=Y*a (p^2+p)+X)
    (hu : a (p^3)=a (p^3-1)+1) :
    ∃ d, 0<d ∧ d≤Y ∧ Y∣d*H ∧ a (p^3-p)=a (p^2+p)*d ∧ Y*a (p^2)<a (p^2+p)*d := by
  have hX := pos _ hp.pos
  have hY := pos (p-1) (by omega)
  have h₁ : p^3-p=(p^2+p)*(p-1) := by
    rw [Nat.mul_sub,mul_one,show (p^2+p)*p=p^3+p^2 by ring]
    omega
  obtain ⟨d,hd⟩ := term_dvd (show p^2+p∣p^3-p by rw [h₁];exact dvd_mul_right ..)
  have h₃ : p^2*(p-1)<p^3-p := by
    rw [h₁];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₄ : p-1∣p^3-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3)
  have h₅ := (disjoint_terms hu (pow_dvd_pow p (by decide : 2≤3)) h₄).mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right (p^2) (p-1))) (term_dvd (dvd_mul_left (p-1) (p^2)))
  have h₆ := (Nat.le_of_dvd (pos _ (Nat.mul_pos (pow_pos hp.pos 2)
    (show 0<p-1 by omega))) h₅).trans_lt (increasing h₃)
  rw [hd,mul_comm,←hy] at h₆
  have h₇ : Y∣a (p^3-p) := by rw [hy];exact term_dvd (h₁ ▸ dvd_mul_left ..)
  have h₈ := disjoint_terms hu (dvd_pow_self p (by decide : 3≠0)) h₄
  rw [←hx,←hy] at h₈
  have h₉ : Y∣d*H := by
    rw [hd,he,mul_assoc,mul_comm H] at h₇
    exact h₈.symm.dvd_of_dvd_mul_left h₇
  have h₁₀ := increasing (show p^3-p<p^3 by
    have : 0<p^3 := by positivity
    omega)
  have h₁₁ := increasing (show p<p^2+p by nlinarith)
  rw [hd,ha] at h₁₀
  refine ⟨d,Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h₆),?_,h₉,hd,h₆⟩
  by_contra! h
  have := Nat.mul_le_mul_left (a (p^2+p)) (show Y+1≤d by omega)
  rw [mul_add,mul_one,mul_comm _ Y] at this
  omega

theorem phi_window :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2+p+1)=a (p^2+p)+1 →
      let Y := a (p-1)
      let H := a (p^2+p)/a p
      a (p^3)=a (p^3-p)+a p ∨
      (Y.gcd H)*a (p^2)+a (p^2+p)<(Y.gcd H)*a (p^2+p) := by
  filter_upwards [prime_phi,eventually_ge_atTop 5] with p h hp₀ hp hu hm hΦ Y H
  have ha := (h hp hu hm hΦ).2
  have hY : 0<Y := pos _ (by omega)
  have hH : a (p^2+p)=a p*H := (Nat.mul_div_cancel' (term_dvd
    (show p∣p^2+p by rw [sq];exact dvd_add (dvd_mul_right ..) dvd_rfl))).symm
  obtain ⟨d,hd,hd₁,hdiv,hc,hs⟩ := step hp (by omega) rfl (show Y=a (p-1) by rfl) hH ha hu
  rcases hd₁.eq_or_lt with rfl|hl
  · exact .inl (by rw [hc,mul_comm];exact ha)
  right
  let g := Y.gcd H
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hY
  have h₁ : Y∣d*g := by
    rw [show d*g=(d*Y).gcd (d*H) from (Nat.gcd_mul_left ..).symm]
    exact Nat.dvd_gcd (dvd_mul_left ..) hdiv
  have h₂ : Y≤(Y-d)*g := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hl) hg)
    (by rw [Nat.sub_mul];exact Nat.dvd_sub (dvd_mul_right ..) h₁)
  have h₃ := Nat.mul_le_mul_left (a (p^2+p)) h₂
  have h₄ := Nat.mul_lt_mul_of_pos_right hs hg
  have h₅ : d+(Y-d)=Y := Nat.add_sub_of_le hl.le
  apply Nat.lt_of_mul_lt_mul_left (a:=Y)
  change Y*(g*a (p^2)+a (p^2+p))<Y*(g*a (p^2+p))
  nlinarith only [h₃,h₄,congrArg (fun z => a (p^2+p)*z*g) h₅]

#print axioms phi_window
end A211384Bridge.Phi
