import A211384WideArcDescent

/-!
# The narrow-boundary alternatives for high powers

Write X=a(p), W=a(p²)−a(p(p−1)). A unit step forces X∣W and
X−1∣W−1. Thus X²∣W with W<X³ is only possible when W=X².
Any other width below X³ precludes the exact tangent for every
divisor of p−1.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 18000

theorem width_congruences {p : ℕ} (hp : p.Prime) (hp' : 3≤p)
    (hs : a (p^2)=a (p^2-1)+1) :
    1<window p ∧ a p∣window p ∧ a p-1∣window p-1 := by
  have h₀ : p*(p-1)<p^2-1 := by
    rw [Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₁ := increasing h₀
  have h₂ : p-1 ∣ p^2-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2)
  have h₃ := Nat.dvd_sub (term_dvd h₂) (term_dvd (dvd_mul_left (p-1) p))
  have h₄ := OMA.A211384.prime_increment p hp' hp
  unfold window
  refine ⟨by omega,Nat.dvd_sub (term_dvd (dvd_pow_self _ (by decide : 2≠0)))
    (term_dvd (dvd_mul_right ..)),?_⟩
  rwa [show a p-1=a (p-1) by omega,show a (p^2)-a (p*(p-1))-1=
    a (p^2-1)-a (p*(p-1)) by omega]

theorem isolate {X W : ℕ} (hx : 2≤X) (hw : 1<W) (hs : X-1∣W-1)
    (h₀ : W<X^3) (h₁ : X^2∣W) : W=X^2 := by
  obtain ⟨r,hr⟩ := h₁
  have h₂ : r<X := Nat.lt_of_mul_lt_mul_left (show X^2*r<X^2*X by rw [←hr,←pow_succ];exact h₀)
  have h₃ : 0<r := Nat.pos_of_mul_pos_left (show 0<X^2*r by omega)
  have h₄ : X^2 ≡ 1 [MOD X-1] := by
    have h : 1 ≡ X [MOD X-1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
    simpa using (h.pow 2).symm
  have h₅ : 1 ≡ W [MOD X-1] := (Nat.modEq_iff_dvd' (by omega)).mpr hs
  have h₆ : 1 ≡ r [MOD X-1] := h₅.trans (by rw [hr];simpa using (h₄.mul_right r))
  have h₇ : X-1∣r-1 := (Nat.modEq_iff_dvd' h₃).mp h₆
  have hr₁ : r=1 := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0<r-1) h₇
    omega
  rw [hr,hr₁,mul_one]

theorem narrow_high {X A W m : ℕ}
    (hx : 2≤X) (hm : 27≤ m) (ha : A=X^m) (hw : W<X^3) :
    (radical A)^1000*W^4100 ≤ A^499 := by
  have hx₀ : 0<X := by omega
  rw [ha,rad_pow X (by omega)]
  have h₀ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_dvd hx₀ (rad_dvd X)) 1000)
    (Nat.pow_le_pow_left hw.le 4100)
  rw [←pow_mul,←pow_add] at h₀
  rw [←pow_mul]
  exact h₀.trans (Nat.pow_le_pow_right hx₀ (by omega))

#print axioms isolate
end A211384Wide
