import A211384GrowthTripleCross
import A211384EdgeNine
import A211384APFourSample

/-!
# Replacing an even shift by the odd predecessor half of a prime
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private def coverage (i top : ℕ) : List ℕ → Bool
  | [] => decide (top < i)
  | y::ys =>
    A211384GreedyTable.prime y &&
    decide (y≤5000000 ∧ y%4=3 ∧ y<2*i) &&
    coverage ((y-1)*5/7+1) top ys

private theorem coverage_sound {i top : ℕ} {ys : List ℕ}
    (hc : coverage i top ys=true) (hl : i ≤ q) (hu : q ≤ top) :
    ∃ y : ℕ, y.Prime ∧ y%4=3 ∧ 7*q≤5*(y-1) ∧ y<2*q := by
  induction ys generalizing i with
  | nil => have := of_decide_eq_true (show decide (top < i)=true from hc);omega
  | cons y ys ih =>
    simp only [coverage,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,h₀,h₁,h₂⟩,hc⟩ := hc
    by_cases h : 7*q≤5*(y-1)
    · exact ⟨y,(A211384GreedyTable.prime_iff h₀).mp hp,h₁,h,by omega⟩
    exact ih hc (by omega)

set_option maxHeartbeats 20000000 in
theorem shifted_prime (hq : 24 ≤ q) :
    ∃ y : ℕ, y.Prime ∧ y%4=3 ∧ 7*q≤5*(y-1) ∧ y<2*q := by
  by_cases hu : q≤1500000
  · exact coverage_sound
      (ys:=[47,59,83,107,151,211,283,383,523,743,1051,1499,2131,3023,4283,6091,8699,
        12391,17683,25247,36011,51439,73483,104971,149939,214163,305927,437011,624271,
        891799,1273939,1819891,2599843]) (by decide +kernel) hq hu
  let m := 3*q/2
  by_cases hm : m≤2^128
  · obtain ⟨u,v,y,_,_,hy,h₀,h₁,h₂,h₃,h₄⟩ := below_power
      (show 2250000≤ m by unfold m;omega) hm
    unfold m at *
    exact ⟨y,hy,by omega,by omega,by omega⟩
  obtain ⟨f,hf⟩ := A211384AP.Four.many_four (show 2^127≤ m by norm_num at hm ⊢;omega)
  obtain ⟨hp,hl,hb,ho⟩ := hf 0
  unfold m at *
  exact ⟨f 0,hp,ho,by omega,by omega⟩

theorem shifted_half (hq : 24 ≤ q) :
    ∃ s, ¬2∣s ∧ 7*q≤10*s ∧ 2*s+1<2*q ∧ 9*mult 2 q≤10*(mult 2 s*mult 2 (2*s+1)) := by
  obtain ⟨y,hy,ho,hl,hu⟩ := shifted_prime hq
  let s := (y-1)/2
  have hs : ¬2∣s ∧ 7*q≤10*s ∧ 2*s+1=y ∧ 1<s := by unfold s;omega
  refine ⟨s,hs.1,hs.2.1,by omega,?_⟩
  rw [hs.2.2.1]
  have hp : a y=a (2*s)+1 := by
    rw [OMA.A211384.prime_increment y (by omega) hy,show y-1=2*s by omega]
  have hm : 2*s≤a (2*s) := increasing.id_le _
  have h₀ : 9*a y≤10*a (2*s) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (show 0<s by omega))
    (pos _ (show 0<y by omega)))
  calc
    _ = mult 2 q*a s*(9*a y) := by ring
    _ ≤ mult 2 q*a q*(10*a (2*s)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (increasing.monotone (by omega : s≤q))) h₀
    _ ≤ a (2*y)*(10*a (2*s)) := by
      rw [←mult_eq]
      exact Nat.mul_le_mul_right _ (increasing.monotone (by omega))
    _ = _ := by rw [mult_eq 2 y,mult_eq 2 s];ring

theorem shifted_third (hr : 1119≤r) (he : ¬Decrease N) (hl : 2*r<N) :
    ∃ t, ¬2∣t ∧ r≤3*t ∧ 20*t≤7*r ∧ 360< mult 2 t := by
  let t := 2*((7*r-20)/40)+1
  have ht : ¬2∣t ∧ r≤3*t ∧ 20*t≤7*r ∧ 380≤t := by unfold t;omega
  refine ⟨t,ht.1,ht.2.1,ht.2.2.1,?_⟩
  by_cases h : 500≤t
  · have := double_floor (small he) h (show 2*t<N by omega)
    omega
  have hv : ∀ i : Fin 500, 380≤ i.val → 360*table5 i.val<table5 (2*i.val) := by
    decide +kernel
  have hw : 360*a t<a (2*t) := by
    rw [←table_eq t (by omega) (by omega),←table_eq (2*t) (by omega) (by omega)]
    exact hv ⟨t,by omega⟩ ht.2.2.2
  rw [mult_eq] at hw
  exact Nat.lt_of_mul_lt_mul_right hw

end A211384GrowthTriple
#print axioms A211384GrowthTriple.shifted_prime
#print axioms A211384GrowthTriple.shifted_half
#print axioms A211384GrowthTriple.shifted_third
