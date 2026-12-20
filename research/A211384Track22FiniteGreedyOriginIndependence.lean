import A211384Track22FiniteGreedyOriginPrivate

/-!
# Private parts use pairwise disjoint prime supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginFamily.private_separate (h : OriginFamily p q z d k m l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : i∈l) (hj : j∈l) (hn : i≠j) :
    (originBid p q z d i l).Coprime (originBid p q z d j l) := by
  have hi' := origin_foot_pos hp hq hz ((prime_rows_iff hz).mp (h.rows hi)).1.1
  have hj' := origin_foot_pos hp hq hz ((prime_rows_iff hz).mp (h.rows hj)).1.1
  exact Nat.Coprime.of_dvd_left
    (corner_restrict hi' hi' (Nat.dvd_refl _) (h.bill_other hp hq hz hj hn.symm))
    (Nat.Coprime.of_dvd_right
      (corner_restrict hj' hj' (Nat.dvd_refl _) (h.bill_other hp hq hz hi hn))
      (residual_coprime_pair hi'))

theorem origin_top_pos (hq : 0<q) (hi : PrimeCut z i) : 0<originTop p q z i := by
  unfold originTop
  split
  · exact Nat.zero_lt_one
  exact q_pos (Nat.zero_lt_of_lt hi.2.large) (Nat.mul_pos hq hi.1.1)

def originRepeat (p q z i : Nat) (l : Finset Nat) :=
  Nat.gcd (riseNum p q i) (riseSideCost p q z i*riseFloor p q z (l.erase i))

theorem OriginFamily.collision (h : OriginFamily p q z d k m l)
    (hh : Peak p q z) (hc : ¬IsPrime z) (hi : i∈l) :
    k*Nat.gcd (originFoot p q z i) (originBill p q z d i l) <
      originTop p q z i*originRepeat p q z i l := by
  have hp := Nat.zero_lt_of_lt hh.pair.left.large
  have hq := Nat.zero_lt_of_lt hh.pair.right.large
  have hz := Nat.zero_lt_of_lt hh.base
  have hi' := (prime_rows_iff hz).mp (h.rows hi)
  have he := h.bid hp hq hz hi
  have h₁ := origin_foot_pos hp hq hz hi'.1.1
  have h₂ := rise_num_pos hp hq hi'.1.1
  have h₃ := origin_top_pos (p:=p) hq hi'
  have hu := Nat.mul_lt_mul_of_pos_right he
    (Nat.gcd_pos_of_pos_left (originBill p q z d i l) h₁)
  rw [originBid,residual_mul] at hu
  have hv := Nat.lt_of_lt_of_le hu
    (Nat.le_of_dvd (Nat.mul_pos h₃ (loss_pos hp hi'.1.1)) (origin_foot_top hp hq hi'.1))
  have hw := Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_left _
    (hh.rise_earlier (rise_cut_large hh.base hc hi') hi'.1.2.1))
  apply Nat.lt_of_mul_lt_mul_right (a:=originReturn p q z i l)
  apply lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq hw ?_)
  rw [Nat.mul_assoc,Nat.mul_comm (originRepeat ..),originRepeat,originReturn,residual_mul]

end A211384Rounding
#print axioms A211384Rounding.OriginFamily.private_separate
#print axioms A211384Rounding.origin_top_pos
#print axioms A211384Rounding.OriginFamily.collision
