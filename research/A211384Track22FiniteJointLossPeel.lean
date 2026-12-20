import A211384Track22FiniteJointLossShiftBound

/-!
# Assigning at most six principal prime deletions to six explicit intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

def jointCharges (x : Nat) (r : Nat) := Q 3 (5*x/r)

def JointFloor (x b : Nat) (e : Finset Nat) :=
  ∀ r∈e, r∈(5*x).primeFactors ∧ b≤r

theorem JointFloor.part (he : JointFloor x b e) (hx : 100≤x) (hr : r∈e) :
    1<5*x/r ∧ r*(5*x/r)=5*x ∧ b≤r := by
  obtain ⟨hu,hv⟩ := he r hr
  obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hu
  have hh := (tie_mass_div hu).1
  have hf := Nat.mul_div_cancel' hd
  refine ⟨?_,hf,hv⟩
  by_contra! h
  rw [show 5*x/r=1 by omega,Nat.mul_one] at hf
  exact Nat.not_prime_mul (by decide : 5≠1) (by omega : x≠1) (hf ▸ hm)

theorem JointFloor.peel (he : JointFloor x b e) (ht : e.card≤k+1)
    (hv : ∀ r : Nat, Nat.Prime r → b<r → c≤r)
    (hw : u≤w)
    (hh : ∀ r∈e,jointCharges x r*a u≤a w) :
    ∃ y f, JointFloor x c f ∧ f.card≤k ∧ y*a u≤a w ∧
      (∏ r∈e,jointCharges x r)=y*(∏ r∈f,jointCharges x r) := by
  by_cases h₀ : e.Nonempty
  · let p := e.min' h₀
    have hp : p∈e := Finset.min'_mem e h₀
    refine ⟨jointCharges x p,e.erase p,?_,?_,hh p hp,(Finset.mul_prod_erase _ _ hp).symm⟩
    · intro r hr
      obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hr
      have hs := (he r hr).1
      have hl : p≤r := Finset.min'_le _ _ hr
      exact ⟨hs,hv _ (Nat.mem_primeFactors.mp hs).1
        (lt_of_le_of_lt (he p hp).2 (lt_of_le_of_ne hl hn.symm))⟩
    rw [Finset.card_erase_of_mem hp]
    omega
  have h₁ : e=∅ := Finset.not_nonempty_iff_eq_empty.mp h₀
  refine ⟨1,∅,by simp [JointFloor],by simp,?_,by simp [h₁]⟩
  rw [Nat.one_mul]
  exact term_mono hw

theorem joint_next (hr : Nat.Prime r) (hu : 7≤b) (hh : ¬2∣b) (hl : b<r) :
    b+2≤r ∧ (b=7 → 11≤r) ∧ (b=13 → 17≤r) ∧ (b=19 → 23≤r) := by
  have ho := odd_prime_not_even (prime_iff.mpr hr) (by omega)
  have ht : ¬3∣r := by intro h;have := (prime_iff.mpr hr).factors 3 h;omega
  omega

end A211384Rounding
#print axioms A211384Rounding.JointFloor.part
#print axioms A211384Rounding.JointFloor.peel
#print axioms A211384Rounding.joint_next
