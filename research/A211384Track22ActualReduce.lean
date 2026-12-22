import A211384Track22ActualCenter
import Mathlib.Data.Nat.Prime.Basic

/-!
# Two explicit chains for small squares
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem three_fall (hx : 81 ≤ x) (hs : a (x^2) ≤ 2*a x^2) :
    ∃ j, 4 ≤ j ∧ j+1 < 2*Nat.log 3 x ∧
      3^(j+2) ≤ x^2 ∧ Q 3 (3*(3^j)) < Q 3 (3^j) := by
  apply fall (by decide : 1 < 3) (by decide : 1 ≤ 4) hx _ hs
  rw [R,three_step,show 4+1=5 by rfl,sample_three.2]
  decide

theorem two_fall (hx : 32 ≤ x) (hs : a (x^2) ≤ 7*a x^2) :
    ∃ j, 5 ≤ j ∧ j+1 < 2*Nat.log 2 x ∧
      2^(j+2) ≤ x^2 ∧ Q 2 (2*(2^j)) < Q 2 (2^j) := by
  apply fall (by decide : 1 < 2) (by decide : 1 ≤ 5) hx _ hs
  rw [R,two_step,show 5+1=6 by rfl,sample_two.2]
  decide

theorem both_falls (hx : 81 ≤ x) (h₂ : ¬ 2 ∣ x) (h₃ : ¬ 3 ∣ x)
    (hs : a (x^2) ≤ 2*a x^2) :
    ∃ i j, 5 ≤ i ∧ 4 ≤ j ∧ 2^(i+2) < x^2 ∧ 3^(j+2) < x^2 ∧
      Q 2 (2*(2^i)) < Q 2 (2^i) ∧ Q 3 (3*(3^j)) < Q 3 (3^j) := by
  obtain ⟨i,hi,_,hi',ha⟩ := two_fall (by omega : 32 ≤ x) (by omega)
  obtain ⟨j,hj,_,hj',hb⟩ := three_fall hx hs
  have strict (b k : ℕ) (hp : Nat.Prime b) (hd : ¬b ∣ x) (hl : b^(k+2) ≤ x^2) :
      b^(k+2) < x^2 := by
    apply Nat.lt_of_le_of_ne hl
    intro he
    apply hd
    have ht : b ∣ x^2 := by rw [←he,Nat.pow_succ'];exact Nat.dvd_mul_right ..
    rw [Nat.pow_two] at ht
    exact (hp.dvd_mul.mp ht).elim id id
  exact ⟨i,j,hi,hj,strict 2 i Nat.prime_two h₂ hi',strict 3 j Nat.prime_three h₃ hj',ha,hb⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.three_fall
#print axioms A211384Rounding.LastFall.two_fall
#print axioms A211384Rounding.LastFall.both_falls
