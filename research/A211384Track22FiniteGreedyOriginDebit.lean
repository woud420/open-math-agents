import A211384Track22FiniteGreedyOriginActive

/-!
# A bound for the full required quotient using all exceptional greedy increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_extra_dvd (hp : 0<p) (hi : 0< i) (z d b : Nat) :
    originLevelCost p z d i∣b*originExtra p z d b i := by
  rw [Nat.mul_comm]
  exact (residual_spec (origin_level_pos hp hi z d)).mp (Nat.dvd_refl _)

theorem origin_pay_split (hp : IsPrime p) (hz : 0<z) (hn : z≤2^n) (d b k : Nat) :
    modulus (p*z)∣b^n*originCloseCost p z d b k*
      (originDeepCost p z d b k*(a z*d)) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [originCloseCost,originClose,Finset.prod_filter]
  refine origin_mod_account hp hz hn
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _) ?_
  intro i hi
  by_cases ha : i∈originActive p z d b
  · rcases le_or_gt (k*i) z with he|he
    · exact origin_piece_zero hp' hi.1 (origin_pool_covers hp'
        (fun _ hj=>origin_deep_row hz hj) (Finset.mem_filter.mpr ⟨ha,he⟩) d) _
    rw [if_pos ⟨ha,he⟩]
    exact Nat.dvd_trans (origin_piece_drop hp' hi.1 (Nat.dvd_mul_left ..))
      (origin_extra_dvd hp' hi.1 z d b)
  have ht : originLevelCost p z d i∣b := of_not_not
    (fun h=>ha (Finset.mem_filter.mpr ⟨(corner_row_iff hz).mpr hi,h⟩))
  exact Nat.dvd_trans (origin_piece_drop hp' hi.1 (Nat.dvd_mul_left ..))
    (Nat.dvd_mul_right_of_dvd ht _)

def originCancel (p q z c : Nat) := K p (q*z)*c

theorem origin_debit (hp : IsPrime p) (hq : 0<q) (hz : 0<z) (hn : z≤2^n)
    (he : a (p*z)=modulus (p*z)) (c b k : Nat) :
    requirement p q z∣b^n*(c*(originDeepCost p z (originCancel p q z c) b k*
      originCloseCost p z (originCancel p q z c) b k)) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv := positive hz
  rw [need_eq hp.large hq hz]
  apply (residual_spec (q_pos hp' hz)).mpr
  apply Nat.dvd_of_mul_dvd_mul_right hv
  rw [quot,he]
  convert origin_pay_split hp hz hn (originCancel p q z c) b k using 1
  unfold originCancel
  ring

end A211384Rounding
#print axioms A211384Rounding.origin_pay_split
#print axioms A211384Rounding.origin_debit
