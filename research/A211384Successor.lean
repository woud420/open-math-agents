import A211384SquarePeriod

/-!
# The first jump after an exceptional prime of A211384

Suppose the term at p²−1 is R(X²−1), where X = a(p) and R divides X.
The term Y = X + D at p+1 divides that product. Reducing X² modulo Y
replaces it by D². Moreover gcd(Y,R) divides D, so Y divides D(D²−1).
-/

namespace A211384Successor
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research

private theorem replace {X D R : ℕ} (hX : 1 ≤ X) (hD : 1 ≤ D)
    (hR : R ∣ X) (hd : X+D ∣ R*(X^2-1)) :
    X+D ∣ R*(D^2-1) ∧ X+D ∣ D*(D^2-1) := by
  have hm : (X^2-1) ≡ (D^2-1) [MOD X+D] := by
    have hx : 1 ≤ X^2 := one_le_pow₀ hX
    have hy : 1 ≤ D^2 := one_le_pow₀ hD
    have he : X^2 + D*(X+D) = D^2 + X*(X+D) := by ring
    have h₁ : X^2 ≡ D^2 [MOD X+D] := by
      have hh := congrArg (fun n => n%(X+D)) he
      simpa [Nat.ModEq,Nat.add_mul_mod_self_right] using hh
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rwa [Nat.sub_add_cancel hx,Nat.sub_add_cancel hy]
  have h₁ := ((hm.mul_left R).dvd_iff dvd_rfl).mp hd
  have h₂ := mul_dvd_mul hR (dvd_refl (D^2-1))
  have h₃ : X+D ∣ X*(D^2-1) := h₁.trans h₂
  have h₄ : X+D ∣ X*(D^2-1) + D*(D^2-1) := by rw [← add_mul]; exact dvd_mul_right ..
  exact ⟨h₁,(Nat.dvd_add_right h₃).mp h₄⟩

set_option maxRecDepth 10000 in
theorem jump {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : a p=2^t)
    (hv : IsPrimePow (a (3*p^2))) (hsmall : a (3*p^2)≤8*(a p)^3) :
    let D := a (p+1) - a p
    let R := a (p^2) - a (p^2-1)
    8 ∣ D ∧ a (p+1) ∣ R*(D^2-1) ∧ a (p+1) ∣ D*(D^2-1) ∧
    a p + 2*D ≤ D^3 ∧ a (p+1) < R*D^2 := by
  obtain ⟨_,r,hr,hrt,hR,he⟩ := A211384SquarePeriod.square_period hp hp5 ht hv hsmall
  have hd : 2^r ∣ a p := ht.symm ▸ Nat.pow_dvd_pow 2 hrt
  have hte : 8 ∣ a p := (Nat.pow_dvd_pow 2 hr).trans hd
  have h12 := prime_with_even_term_mod_twelve hp hp5 (by omega)
  have h8 := (show 8 ∣ a 12 by decide +kernel).trans
    (term_dvd (show 12 ∣ p+1 by omega))
  let D := a (p+1) - a p
  have hh := A211384Prefix.increasing (show p < p+1 by omega)
  have hd8 : 8 ∣ D := Nat.dvd_sub h8 hte
  have d1 : 1 < D := by unfold D at *; omega
  have hgt : 0 < a p := positive _ hp.pos
  have hx : a p+D = a (p+1) := by unfold D; omega
  have hfac : p+1 ∣ p^2-1 := by
    refine ⟨p-1,?_⟩
    rw [Nat.mul_sub,mul_one,add_mul,one_mul,sq]
    omega
  have hdiv : a p+D ∣ 2^r*((a p)^2-1) := by
    have hprev : a (p^2-1) = 2^r*((a p)^2-1) := by
      rw [Nat.mul_sub,mul_one,← he]
      omega
    rw [← hprev,hx]
    exact term_dvd hfac
  obtain ⟨h₁,h₂⟩ := replace hgt d1.le hd hdiv
  rw [hx] at h₁ h₂
  have hpos : 0 < 2^r := by positivity
  have hd2 : 1 < D^2 := one_lt_pow₀ d1 (by decide)
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (show 0 < D by omega) (Nat.sub_pos_of_lt hd2)) h₂
  have h₄ := Nat.le_of_dvd (Nat.mul_pos hpos (Nat.sub_pos_of_lt hd2)) h₁
  rw [Nat.mul_sub,mul_one] at h₃ h₄
  dsimp only
  rw [hR]
  refine ⟨hd8,h₁,h₂,?_,?_⟩
  · change a p + 2*D ≤ D^3
    rw [pow_succ']
    omega
  · change a (p+1) < 2^r*D^2
    omega

end A211384Successor
