import A211384Dual18Left

/-!
# Two deletions of size at least 121 without any earlier-counterexample hypothesis

At a first doubling quotient below four the only possible exceptions
are five specified shapes, and each forces the quotient to equal three.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


private theorem twice_impossible (hl : FirstLow (2*m)) (hv : mult 2 (2*m)=2)
    (hc : CofactorCover m k) (hk : 0<k) (hh : k≤14) : False := by
  have hd := hl.large
  have hm := A211384Low18.first_twice_gap hl
  have ha := first_exact hl hv
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,ha] at hm
  have hs := Nat.le_of_dvd (Nat.mul_pos hk (pos _ (by omega))) (hc.modulus (by omega))
  have := hs.trans (Nat.mul_le_mul_right _ hh)
  omega

theorem special_three (hl : FirstLow d) (hs : Special d) : mult 2 d=3 := by
  have h₀ := hl.large
  have h₁ := hl.2.1
  have h₂ := mult_lower (by omega : 0<d) 2
  by_contra! hh
  have hv : mult 2 d=2 := by omega
  rcases hs with ⟨q,hq,rfl|rfl|rfl|rfl|rfl⟩
  · rw [show 16*q=2*(2^3*q) by omega] at hl hv
    exact twice_impossible hl hv (cover_pow_prime hq 3) (by decide +kernel) (by decide +kernel)
  · rw [show 32*q=2*(2^4*q) by omega] at hl hv
    exact twice_impossible hl hv (cover_pow_prime hq 4) (by decide +kernel) (by decide +kernel)
  · obtain ⟨_,h₃,h₄,_⟩ := A211384Edge18.first49 hl hq
    have h₅ := mult_eq 2 (49*q)
    rw [hv,show 2*(49*q)=98*q by omega] at h₅
    have := pos _ (show 0<7*q by omega)
    omega
  · rw [show 64*q=2*(2^5*q) by omega] at hl hv
    exact twice_impossible hl hv (cover_pow_prime hq 5) (by decide +kernel) (by decide +kernel)
  exact first81 hl hq hv

theorem genuine_joint (hl : FirstLow d) :
    TwoLoss 121 4 d ∨ (Special d ∧ mult 2 d=3) := by
  have hd := hl.large
  have hf : A211384Jump17.Failure 2 8 4 d :=
    ⟨by omega,by have := hl.2.1;omega,fun _ => before_low hl⟩
  rcases first_factors hl with hj|hs
  · exact .inl (hf.both (by decide) hj)
  exact .inr ⟨hs,special_three hl hs⟩

theorem first_joint121 (hl : FirstLow d) (hv : mult 2 d=2) :
    TwoLoss 121 4 d ∧ a d=M d ∧
    (∀ p, 2≤p → p∣d → 2*p^2 < mult p (d/p)) ∧
    (∀ p, 0<p → p∣d → p^13 ≤ (2*mult p (d/p))^5 ∧
      p^13*(mult 2 (d/p))^5 ≤ 2^13*(2*mult p (d/p))^5) := by
  refine ⟨(genuine_joint hl).resolve_right (by rintro ⟨_,h⟩;omega),first_exact hl hv,
    fun _ => strict_divisor hl hv,?_⟩
  intro p hp h
  have hx := Nat.mul_div_cancel' h
  have hh := power_two_targets (m:=d/p) (by rwa [hx]) hp
  rwa [hx,hv] at hh

end A211384Dual18
#print axioms A211384Dual18.genuine_joint
#print axioms A211384Dual18.first_joint121
