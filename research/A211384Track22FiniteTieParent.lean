import A211384Track22FiniteTieFifthDescent

/-!
# Matching each redundant odd cofactor to a distinct earlier cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieOddSet (x : Nat) := (Finset.range (x+1)).filter
  (fun r=>r=3 ∨ (5≤r ∧ (r%6=1 ∨ r%6=5)))

def tieStart (r : Nat) := r=3 ∨ r=5 ∨ 13≤r ∧ r%6=1

instance tieStartDecide (r : Nat) : Decidable (tieStart r) := by
  unfold tieStart
  infer_instance

def tieParent (r : Nat) := if r=7 then 3 else 3*(r/6)+1+(r/6)%2

theorem tie_odd_prime (hr : r∈x.primeFactors) (ht : r≠2) : r∈tieOddSet x := by
  obtain ⟨hp,hd,hx⟩ := Nat.mem_primeFactors.mp hr
  have hl := Nat.le_of_dvd (by omega : 0<x) hd
  have ho := (prime_iff.mpr hp).factors 2
  have hm := (prime_iff.mpr hp).factors 3
  have := hp.two_le
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
  have := Nat.mod_lt r (by decide : 0<6)
  interval_cases hh : r%6 <;> omega

theorem tie_parent_bounds (hr : r∈tieOddSet x) (hh : ¬tieStart r) :
    tieParent r∈tieOddSet x ∧ 2*tieParent r≤r ∧ 6*(r/6)≤2*tieParent r ∧
      2*tieParent r<6*(r/6)+6 := by
  obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hr
  rw [Finset.mem_range] at ht
  unfold tieStart at hh
  rw [tieParent,tieOddSet,Finset.mem_filter,Finset.mem_range]
  split <;> omega

theorem tie_parent_unique (hr : r∈tieOddSet x) (hh : ¬tieStart r)
    (hs : s∈tieOddSet x) (hv : ¬tieStart s) (he : tieParent r=tieParent s) :
    r=s := by
  have h₁ := tie_parent_bounds hr hh
  have h₂ := tie_parent_bounds hs hv
  obtain ⟨_,ht⟩ := Finset.mem_filter.mp hr
  obtain ⟨_,hl⟩ := Finset.mem_filter.mp hs
  unfold tieStart at hh hv
  rw [tieParent,tieParent] at he
  split at he <;> split at he <;> omega

end A211384Rounding
#print axioms A211384Rounding.tie_odd_prime
#print axioms A211384Rounding.tie_parent_bounds
#print axioms A211384Rounding.tie_parent_unique
