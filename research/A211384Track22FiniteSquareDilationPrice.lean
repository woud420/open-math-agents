import A211384Track22FiniteSquareDilationMiss

/-!
# Paying for all exceptional jumps with binary logarithms
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


theorem dilation_count {S : Finset ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ}
    (h : ∀ i∈S, 0<f i ∧ g i≤W ∧ 2*(a (f i))^R≤(a (g i))^R)
    (h' : ∀ i∈S, ∀ j∈S, i<j → g i≤f j) :
    #S≤R*Nat.log 2 (a W)+R := by
  let b := fun i=>Nat.log 2 (a (f i)^R)
  have hu (i) (hi : i∈S) : b i<Nat.log 2 (a (g i)^R) := by
    obtain ⟨hp,_,hd⟩ := h i hi
    apply Nat.le_log_of_pow_le (by decide)
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_log_le_self _ (Nat.pow_pos (positive hp)).ne')) hd
  have hv : #S≤#(range (Nat.log 2 (a W^R))) := by
    apply card_le_card_of_injOn b
    · intro i hi
      exact mem_range.mpr (Nat.lt_of_lt_of_le (hu i hi)
        (Nat.log_mono_right (Nat.pow_le_pow_left (term_mono (h i hi).2.1) R)))
    intro i hi j hj he
    have h₀ : ∀ i∈S, ∀ j∈S, i<j → b i<b j :=
      fun i hi j hj hl=>Nat.lt_of_lt_of_le (hu i hi)
        (Nat.log_mono_right (Nat.pow_le_pow_left (term_mono (h' i hi j hj hl)) R))
    exact Nat.le_antisymm (le_of_not_gt (fun ht=>(h₀ j hj i hi ht).ne he.symm))
      (le_of_not_gt (fun ht=>(h₀ i hi j hj ht).ne he))
  rw [card_range] at hv
  have ht := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_succ_log_self
    (by decide : 1<2) (a W))) R
  have := Nat.log_mono_right (b:=2) ht
  rw [←Nat.pow_mul,Nat.log_pow (by decide),Nat.succ_mul,Nat.mul_comm] at this
  omega

theorem dilation_ceiling (h : BinaryCap r W) (hr : 2≤r) (hw : 2≤W)
    (ht : W≤2^(m+1)) :
    Nat.log 2 (a W)≤(m+2)*(Nat.log 2 r+1) := by
  have bound : a W ≤ r^(m+2) := by
    induction m generalizing W with
    | zero =>
      rw [show W=2 by omega, show a 2=3 by decide]
      exact Nat.le_trans (by decide : 3≤2^(0+2)) (Nat.pow_le_pow_left hr _)
    | succ m ih =>
      let d := (W+1)/2
      by_cases he : d=1
      · rw [show W=2 by unfold d at *;omega, show a 2=3 by decide]
        have := Nat.pow_le_pow_left hr (m+1+2)
        have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤m+1+2)
        omega
      have hd : 2≤d := by unfold d at *;omega
      have hl : d≤W := by unfold d;omega
      have hu : d≤2^(m+1) := by
        unfold d
        rw [Nat.pow_succ _ (m+1)] at ht
        omega
      have hi := ih (fun i hi hi'=>h _ hi (Nat.le_trans hi' hl)) hd hu
      rw [Nat.pow_succ' (m:=r) (n:=m+2)]
      exact Nat.le_trans (term_mono (by unfold d;omega : W≤2*d))
        (by rw [←quot];exact Nat.mul_le_mul (h _ hd hl) hi)
  have hi := Nat.log_mono_right (b:=2) (Nat.le_trans bound (Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) r)) (m+2)))
  rwa [←Nat.pow_mul,Nat.log_pow (by decide),Nat.mul_comm] at hi

end A211384Rounding
#print axioms A211384Rounding.dilation_count
#print axioms A211384Rounding.dilation_ceiling
