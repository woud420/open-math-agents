import A211384Track22HalvingJump
import A211384Track22DeletionList

/-!
# Separate shifted doubling intervals for a list of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def gridStep (i : Nat) := 2^(i+1)-1

theorem gridStep_positive (i : Nat) : 0<gridStep i ∧ ¬2∣gridStep i := by
  have := Nat.pow_pos (by decide : 0<2) (n:=i)
  rw [gridStep,Nat.pow_succ,Nat.mul_comm _ 2]
  omega

theorem gridStep_next (i : Nat) : 2*gridStep i+1=gridStep (i+1) := by
  have := Nat.pow_pos (by decide : 0<2) (n:=i+1)
  unfold gridStep
  rw [Nat.pow_succ _ (i+1),Nat.mul_comm _ 2]
  omega

theorem gridStep_mono (h : i≤j) : gridStep i≤gridStep j :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.succ_le_succ h)) _

theorem Prior.grid_collect (h : Prior n) (ho : l.Pairwise (· < ·)) (hx : 1<x)
    (hd : ∀ d∈l, x≤d) (hn : y<n)
    (hfit : ∀ d∈l, 2*(2^(i+l.length)-1)*d≤y) :
    fee 2 l*a (gridStep i*x)≤a y ∨ l=[] := by
  induction l generalizing i x with
  | nil => exact .inr rfl
  | cons d l ih =>
    left
    have hxd := hd d (.head _)
    have hsize := hfit d (.head _)
    rw [List.length_cons,←Nat.add_assoc] at hsize
    change 2*gridStep (i+l.length)*d≤y at hsize
    have hp := (gridStep_positive i).1
    have ha := gridStep_mono (by omega : i≤i+l.length)
    have hu := Nat.le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 ha)) hsize
    rw [Nat.mul_assoc] at hu
    have he := h.scale twoPrime (by omega : 1<d) hp
      (.inr (gridStep_positive _).2) (Nat.lt_of_le_of_lt hu hn)
    have hh := Nat.mul_le_mul he (term_mono (Nat.mul_le_mul_left (gridStep i) hxd))
    rw [quot] at hh
    rw [fee_cons,Nat.mul_right_comm]
    by_cases hl : l=[]
    · subst l
      rw [fee_nil,Nat.mul_one]
      exact Nat.le_trans hh (term_mono hu)
    have hf : ∀ u∈l, d≤u := fun u hm => Nat.le_of_lt ((List.pairwise_cons.mp ho).1 u hm)
    have hs : ∀ u∈l, 2*(2^(i+1+l.length)-1)*u≤y := by
      intro u hm
      have := hfit u (.tail _ hm)
      rwa [List.length_cons,←Nat.add_assoc,Nat.add_right_comm i] at this
    have hv := (ih (i:=i+1) (List.pairwise_cons.mp ho).2 (by omega : 1<d) hf hs).resolve_right hl
    rw [Nat.mul_comm _ (fee ..)]
    apply Nat.le_trans _ hv
    apply Nat.mul_le_mul_left
    refine Nat.le_trans hh (term_mono ?_)
    rw [←gridStep_next,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end A211384Rounding
#print axioms A211384Rounding.gridStep_positive
#print axioms A211384Rounding.gridStep_next
#print axioms A211384Rounding.gridStep_mono
#print axioms A211384Rounding.Prior.grid_collect
