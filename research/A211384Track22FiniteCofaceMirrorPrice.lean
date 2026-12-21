import A211384Track22FiniteCofaceMirrorMin

/-!
# The distant factors leave enough room to charge all the retained gains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def mirrorGain (p z r : Nat) := risePart p p z (z/r)

def MirrorSet (p z b d c : Nat) (l : Finset Nat) :=
  l⊆tailFront p z ∧
  MirrorMin (tailDebt p p z b d) c (tailRow p p z b d) (tailWeight z)
    (mirrorGain p z) l (tailFront p z)

theorem Peak.mirror_price (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hh : a (z-1)<2*(slots p p z+1)) (hb : 0<b) (hd : 0<d)
    (ht : tailTotal p p z b d c^2≤a (z-1)) :
    c*(∏ r∈tailFront p z,tailWeight z r)*cornerNum p p z<tailDebt p p z b d := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hr := requirement_pos hp' hp' hz'
  have ha := tail_debt_pos (b:=b) (d:=d) hp' hp' hz'
  have hg := (residual_spec hr (v:=tailBill p p z b d)).mp (Nat.dvd_refl _)
  rw [Nat.mul_comm] at hg
  have he := lt_of_lt_of_le (corner_num_slots hp.large hp.large hz').1
    (Nat.le_of_dvd (Nat.mul_pos (tail_bill_pos hp' hp' hb hd) ha) hg)
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')
  exact mirror_cost hh (h.before.tail_pay hp hz hn hc 4) he
    (Finset.prod_pos fun _ hi=>tail_weight_pos hi) ht

theorem Peak.mirror_select (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hc : ¬Nat.Prime z) (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z) :
    ∃ l,MirrorSet p z (Nat.lcmUpto (tailGoal z)) d (z^tailGoal z) l := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt h.base
  have he := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')
  have hl : (tailFront p z).lcm (mirrorGain p z)∣cornerNum p p z :=
    Finset.lcm_dvd fun _ hi=>rise_cost_dvd hp' hp' hz'
      (joint_index (Finset.mem_filter.mp hi).1)
  have ha := h.mirror_price hz hc hh (Nat.lcmUpto_pos _) hd
    (h.before.tail_total hn h.base hu (tie_lcm_limit _) hd' le_rfl)
  exact mirror_min (tail_debt_pos hp' hp' hz') (tail_row_cover hp hp hz' he _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd (corner_num_pos hz') hl)) ha)

end A211384Rounding
#print axioms A211384Rounding.Peak.mirror_price
#print axioms A211384Rounding.Peak.mirror_select
