import A211384Track22FourBoundResult
import A211384Track22OffsetLPeriodicAny
import A211384Track22FiniteSmooth

/-!
# Removing the growth assumption for multiples of seven and shifted powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_four_seven (b c : Nat) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      3≤p → 3≤q → 3≤r → 3≤s → w≤p*(q*(r*s)) → 2*(p*(q*(r*s)))<n →
      7∣p*(q*(r*s)) → Q 2 (p*(q*(r*s)))≤b → c*modulus (p*(q*(r*s)))<a (p*(q*(r*s))) := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.four_seven b c
  refine ⟨u+1,?_⟩
  intro n p q r s h _ _ _ _ _ _ _ _ hx hn
  have := hu n h
  omega

theorem finite_five_shift (b t : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b → IsPrime p →
      p^k∣x → w≤k → x%4=2 ∧ t<p ∧
      ∃ j, 0<j ∧ j≤w ∧ OddBand n b (2*p^j-1) ∧
        ∃ l : List Nat, PrimesOver l t ∧ l.prod=2*p^j-1 ∧ l.length=5 := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_unbounded_target b t
  refine ⟨u+1,?_⟩
  intro n x p k h hx hn _ hp hd hk
  have := hu n h
  have := Nat.le_of_dvd hx hd
  have := Nat.lt_two_pow_self (n:=k)
  have := Nat.pow_le_pow_left (by have := hp.large;omega : 2≤p) k
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_four_seven
#print axioms A211384Rounding.finite_five_shift
