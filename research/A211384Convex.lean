import A211384PrimeMirror
import A211384OddSquare

/-!
# A lower bound on both gaps at a symmetric product

Put E = X−U, F = A−X. Exact multiplication at p²−s² gives
E² = U(F−E) + g. Since g < X < F², necessarily E < F.
The common divisors of the three predecessor indices amplify the bound.
-/

namespace A211384PrimeMirror
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Joint

set_option maxHeartbeats 1200000

private theorem arithmetic {X U A E F g : ℕ}
    (hu : U+E=X) (ha : X+F=A) (hg : U*A+g=X^2)
    (hl : 0 < g) (hs : g < X) (hf : X < F^2) :
    E < F ∧ U*(F-E) < E^2 := by
  have h : E < F := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 2
    have h₂ := Nat.mul_le_mul_left U h
    rw [← ha,← hu] at hg
    nlinarith
  refine ⟨h,?_⟩
  rw [← ha,← hu] at hg
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left U h.le
  have he : E^2 + U*E = U*F + g := by nlinarith
  omega

theorem convex {p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (he : a (p^2) = (a p)^2)
    (hm : a (p^2-s^2) = a (p+s)*a (p-s)) :
    left p s < right p s ∧ a (p-s)*(right p s-left p s) < (left p s)^2 := by
  have hp3 : 3 ≤ p := by nlinarith
  obtain ⟨hl,hg,_⟩ := residues hp hp3 he (by omega) hs'
  have hd := (A211384OddSquare.signed hp hp3 (by decide : 2 ≤ 2) he
    (A211384GapDescent.equality hp hp3 he)).2.1
  have hf := hd.trans_le (Nat.pow_le_pow_left
    (Nat.sub_le_sub_right (increasing.monotone (show p+1 ≤ p+s by omega)) (a p)) 2)
  apply arithmetic (g:=gap p s) (X:=a p) (A:=a (p+s))
    (Nat.add_sub_of_le (increasing.monotone (Nat.sub_le ..)))
    (Nat.add_sub_of_le (increasing.monotone (by omega))) _ (by nlinarith) hg hf
  rw [mul_comm,← hm,← he]
  exact Nat.add_sub_of_le (increasing.monotone (Nat.sub_le ..))

theorem root {p s d : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (ht' : (p-s).Prime) (he : a (p^2) = (a p)^2)
    (hu : (a (p-s)).Prime) (hc : a (p+s) < 2*a (p-s))
    (hd : d ∣ p-1) (hd' : d ∣ s) :
    a (p-s)*a d < (left p s)^2 := by
  have hm := (prime hp hs hs' ht he hu hc).1
  obtain ⟨hi,hl⟩ := convex hp hs hs' he hm
  have hl' : s+3 ≤ p := by
    by_cases h : s=2
    · subst s; omega
    nlinarith
  have hb : d ∣ p-s-1 := by
    rw [show p-s-1=p-1-s by omega]; exact Nat.dvd_sub hd hd'
  have ha : d ∣ p+s-1 := by
    rw [show p+s-1=p-1+s by omega]; exact dvd_add hd hd'
  have h₀ := term_dvd hd
  have h₁ := term_dvd hb
  have h₂ := term_dvd ha
  have h₃ : a d ∣ right p s := by
    unfold right
    rw [OMA.A211384.prime_increment _ (by omega) ht,OMA.A211384.prime_increment p (by omega) hp,
      Nat.add_sub_add_right]
    exact Nat.dvd_sub h₂ h₀
  have h₄ : a d ∣ left p s := by
    unfold left
    rw [OMA.A211384.prime_increment p (by omega) hp,OMA.A211384.prime_increment _ (by omega) ht',
      Nat.add_sub_add_right]
    exact Nat.dvd_sub h₀ h₁
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.sub_pos_of_lt hi)
    (Nat.dvd_sub h₃ h₄))).trans_lt hl

end A211384PrimeMirror
