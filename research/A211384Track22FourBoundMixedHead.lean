import A211384Track22FourBoundMixedChain

/-!
# Controlling the smallest deletion index of the trial
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

variable {l : List Nat}

theorem ThirteenTrial.head (h : ThirteenTrial n b x u) (ho : (d::l).Pairwise (· < ·))
    (hl : ∀ y∈d::l, Removed 13 x y) (hw : StartsThirteen d l)
    (hm : Q 13 x≤c*fee 13 (d::l)) :
    Q 13 d≤c*(b^17)^(l.length+1) := by
  apply Nat.le_of_mul_le_mul_right _ (fee_pos (by decide) h.pos hl)
  have := h.chain ho hl hw
  rw [Nat.mul_comm c,Nat.mul_assoc]
  exact Nat.le_trans this (Nat.mul_le_mul_left _ hm)

theorem ThirteenTrial.head_bound (h : ThirteenTrial n b x u) (ho : (d::l).Pairwise (· < ·))
    (hl : ∀ y∈d::l, Removed 13 x y) (hm : Q 13 x≤c*fee 13 (d::l))
    (hw : (d::l).length≤w) :
    Q 13 d≤(b+c+2)^(17*w+1) ∨
      ∃ y, Removed 13 x y ∧ d<y ∧ Q 13 y≤(b+c+2)^(17*w+1)*Q 13 d := by
  have lim (i : Nat) (hi : i≤w) : c*(b^17)^i≤(b+c+2)^(17*w+1) := by
    rw [←Nat.pow_mul,Nat.pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.le_trans
      (Nat.pow_le_pow_left (by omega : b≤b+c+2) _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hi)))
  by_cases hh : StartsThirteen d l
  · exact .inl (Nat.le_trans (h.head ho hl hh hm) (lim _ hw))
  cases l with
  | nil => exact False.elim (hh trivial)
  | cons y l =>
    obtain ⟨hi,hj⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd,hk⟩ := List.forall_mem_cons.mp hl
    have hy := hk y (.head _)
    have hv := hi y (.head _)
    have hh' : StartsThirteen y l := by
      cases l with
      | nil => trivial
      | cons z l =>
        exact (h.adjacent hd hy (hk z (.tail _ (.head _))) hv
          ((List.pairwise_cons.mp hj).1 _ (.head _))).resolve_left hh
    rw [fee_cons,←Nat.mul_assoc] at hm
    have hu := h.head hj hk hh' hm
    rw [Nat.mul_right_comm] at hu
    refine .inr ⟨y,hy,hv,Nat.le_trans hu (Nat.mul_le_mul_right _ (lim _ ?_))⟩
    rw [List.length_cons,List.length_cons] at hw
    omega

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.head
#print axioms A211384Rounding.ThirteenTrial.head_bound
