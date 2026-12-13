import A211384WideGridSquare
import A211384ABCMass

/-!
# Distinct radicals in an interval below a common endpoint

For any l distinct positive numbers x lying in [A−W,A), each
addition x+(A−x)=A has difference at most W. Effective abc gives
a lower bound for each individual radical. Their overlap costs
at most one factor W per pair, even for non-coprime terms.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset
set_option maxHeartbeats 1800000

variable {A W : ℕ} {S : Finset ℕ}

theorem gcd_prod {x : ℕ} (hx : 0<x) (hpos : ∀ y∈S, 0<y)
    (hg : ∀ y∈S, x.gcd y≤W) : x.gcd (∏ y ∈ S, y)≤W^#S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h₀ := ih (fun y hy => hpos y (mem_insert_of_mem hy))
      (fun y hy => hg y (mem_insert_of_mem hy))
    have h₁ := hg i (mem_insert_self ..)
    have h₂ := Nat.gcd_pos_of_pos_left i hx
    have h₃ := Nat.gcd_pos_of_pos_left (∏ y∈s, y) hx
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (Nat.le_of_dvd (Nat.mul_pos h₂ h₃)
      (Nat.gcd_mul_right_dvd_mul_gcd x i (∏ y∈s, y))).trans (Nat.mul_le_mul h₁ h₀)

theorem joint_rad {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    (ht : (heightThreshold η:ℝ) ≤ L A-L W)
    (h : ∀ x∈S, 0<x ∧ x<A ∧ A≤x+W) :
    (#S:ℝ)*((1-η)*L A-L (radical A)) ≤
    L (radical (∏ x∈S,x)) + (#S:ℝ)*(#S+1)/2 * L W := by
  induction S using Finset.induction_on with
  | empty => simp [radical,L]
  | @insert i s hi ih =>
    have h₀ (y : ℕ) (hy : y∈s) := h y (mem_insert_of_mem hy)
    have h₁ := ih h₀
    obtain ⟨hip,hi',hw'⟩ := h i (mem_insert_self ..)
    have hg (y : ℕ) (hy : y∈s) : i.gcd y≤W := by
      obtain ⟨_,hy',hwy⟩ := h₀ y hy
      have hne : i≠y := by intro he;exact hi (he.symm ▸ hy)
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
          (Nat.dvd_sub (Nat.gcd_dvd_right i y) (Nat.gcd_dvd_left i y))).trans (by omega)
      exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (Nat.dvd_sub (Nat.gcd_dvd_left i y) (Nat.gcd_dvd_right i y))).trans (by omega)
    let T := ∏ y∈s,y
    have hT : 0<T := prod_pos fun y hy => (h₀ y hy).1
    have hg' := gcd_prod hip (fun y hy => (h₀ y hy).1) hg
    have h₂ := Nat.gcd_pos_of_pos_left T hip
    have h₃ := lmono (rad_pos h₂) ((Nat.le_of_dvd h₂ (rad_dvd _)).trans hg')
    rw [lpow] at h₃
    have h₄ : radical (i.gcd T) * radical (i*T)=radical i*radical T :=
      Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul _ _ id
    have h₅ := congrArg L h₄
    rw [lmul (rad_pos h₂) (rad_pos (Nat.mul_pos hip hT)),lmul (rad_pos hip) (rad_pos hT)] at h₅
    have h₆ : 0<A-i := by omega
    have h₇ := lmono h₆ (show A-i≤W by omega)
    have h₈ := difference hη hη' hip h₆ (show i+(A-i)=A by omega)
      (by linarith only [ht,h₇])
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    change (#s+1:ℝ)*((1-η)*L A-L (radical A)) ≤
      L (radical (i*T)) + (#s+1:ℝ)*(#s+1+1)/2 * L W
    linarith only [h₁,h₃,h₅,h₇,h₈]

#print axioms joint_rad
end A211384Wide
