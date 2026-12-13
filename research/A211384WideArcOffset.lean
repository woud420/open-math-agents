import A211384WideArcPair

/-!
# A lower bound around p inside the exact arc

For every positive odd k with k²<p, the index n=(p²−k²)/2 lies in
the half interval and both p−k and p+k divide n. These divisors
produce simultaneous residue conditions on its square deficit.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384BoxUpper
set_option maxHeartbeats 2000000

theorem arc_offset {p j k e Q : ℕ}
    (hp : p.Prime) (hp' : 3≤p) (hj : p-1=2*j)
    (hk : Odd k) (hk' : k^2<p) (he : 2≤e) (hQ : 0<Q)
    (hl : Q*a (p*j)+2*a p=2*a p^e) (harc : Arc p j e Q) :
    let X := a p
    let D := X-a (p-k)
    let F := a (p+k)-X
    X < 2*(D^e+F^e)+D := by
  intro X D F
  have h₀ := Nat.odd_iff.mp hk
  have hk₀ : 0<k := by omega
  have hk₁ : k<p := lt_of_le_of_lt (Nat.le_self_pow (by decide) k) hk'
  have h₁ : 2∣p-k := by omega
  have h₂ : 2∣p+k := by omega
  let n := (p-k)*((p+k)/2)
  have h₃ : 2*n=(p-k)*(p+k) := by unfold n;rw [mul_left_comm,Nat.mul_div_cancel' h₂]
  have h₄ : p+k∣n := by
    refine ⟨(p-k)/2,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [h₃,mul_left_comm 2 (p+k),Nat.mul_div_cancel' h₁,mul_comm]
  have h₅ : 2*n+k^2=p^2 := by
    rw [h₃,Nat.sub_mul]
    have h₆ := Nat.mul_le_mul_right (p+k) hk₁.le
    have h₇ : p*(p+k)+k^2=p^2+k*(p+k) := by ring
    omega
  have h₆ : p^2=2*(p*j)+p := by rw [show p=2*j+1 by omega];ring
  have hn : p*j<n := by omega
  have hn' : n≤p*j+j := by
    have : 0<k^2 := by positivity
    omega
  obtain ⟨E,hE,_,hE',_⟩ := harc n hn.le hn'
  have hE₁ : E<X := by
    have := Nat.mul_lt_mul_of_pos_left (SuperGrowth.increasing hn) hQ
    unfold X
    omega
  have h₇ : ∀ r : ℕ, r∣n → 2*X^e ≡ 2*E [MOD a r] := by
    intro r hr
    rw [show 2*X^e=Q*a n+2*E from hE'.symm]
    simpa using (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right (term_dvd hr) Q)).add_right (2*E)
  have h₈ : a (p-k)<X := SuperGrowth.increasing (by omega)
  have h₉ : X<a (p+k) := SuperGrowth.increasing (by omega)
  refine pair_gap he (Nat.sub_pos_of_lt h₈) (Nat.sub_pos_of_lt h₉) ?_ hE hE₁ ?_ ?_
  · have h₁₀ : 3∣a (p-k) := (show 3∣a 2 by decide).trans (term_dvd h₁)
    have h₁₁ : 3∣a (p+k) := (show 3∣a 2 by decide).trans (term_dvd h₂)
    have h₁₂ : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd (by omega))
    have h₁₃ := OMA.A211384.prime_increment p hp' hp
    unfold F D X
    omega
  · rw [show X-D=a (p-k) by unfold D;omega]
    exact h₇ _ (dvd_mul_right ..)
  rw [show X+F=a (p+k) by unfold F;omega]
  exact h₇ _ h₄

#print axioms arc_offset
end A211384Wide
