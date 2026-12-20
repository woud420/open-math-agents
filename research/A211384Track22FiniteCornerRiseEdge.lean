import A211384Track22FiniteCornerRiseObstacle

/-!
# Single-row cancellation or a common numerator factor at every row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem rise_part_mul (p q z i : Nat) :
    risePart p q z i*riseSideCost p q z i=riseNum p q i := by
  have ht : riseSideCost p q z i∣riseNum p q i := Nat.gcd_dvd_left ..
  rw [risePart,residual,Nat.gcd_eq_right ht,Nat.div_mul_cancel ht]

theorem rise_part_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    0<risePart p q z i := Nat.pos_of_dvd_of_pos (residual_dvd ..) (rise_num_pos hp hq hi)

theorem rise_debt_pos (hp : 0<p) (hh : ∀ i∈l, 0< i) : 0<debtLCM p q l := by
  have hv : 0<∏ i∈l, lossDiv p q i := Finset.prod_pos fun i hi=>loss_pos hp (hh i hi)
  exact Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi) hv

theorem RiseMinimal.single (h : RiseMinimal p q z m {i}) (hp : Peak p q z) :
    m<riseSideCost p q z i := by
  have hh := h.fails
  simp [riseFloor,debtLCM] at hh
  obtain ⟨hi,ht⟩ := h.rows i (Finset.mem_singleton_self _)
  have hl := Nat.lt_of_lt_of_le hh (hp.rise_earlier ht hi.2.1)
  rw [←rise_part_mul p q z i,Nat.mul_comm m] at hl
  exact Nat.lt_of_mul_lt_mul_left hl

theorem RiseMinimal.edge (h : RiseMinimal p q z 1 l) (hp : Peak p q z)
    (hi : i∈l) (hl : 1<l.card) :
    1<Nat.gcd (risePart p q z i) (riseFloor p q z (l.erase i)) := by
  have he : ({i} : Finset Nat) ⊂ l :=
    ⟨Finset.singleton_subset_iff.mpr hi,fun hh=>by
      have := Finset.card_le_card hh
      rw [Finset.card_singleton] at this
      omega⟩
  have hh := h.split (Nat.zero_lt_of_lt hp.pair.left.large)
    (Nat.zero_lt_of_lt hp.pair.right.large) (Nat.zero_lt_of_lt hp.base)
    he (Finset.erase_ssubset hi) (by simp [hi])
  simp [debtLCM,riseFloor] at hh
  exact Nat.lt_of_le_of_lt (Nat.gcd_pos_of_pos_left _
    (loss_pos (Nat.zero_lt_of_lt hp.pair.left.large) (h.rows i hi).1.1)) hh

end A211384Rounding
#print axioms A211384Rounding.rise_part_mul
#print axioms A211384Rounding.rise_debt_pos
#print axioms A211384Rounding.RiseMinimal.single
#print axioms A211384Rounding.RiseMinimal.edge
