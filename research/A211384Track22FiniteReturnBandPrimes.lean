import A211384Track22FiniteReturnBandOdd

/-!
# Prime product bounds at small least factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_band_tail {S T : Finset Nat} (hr : ∀ r∈S, Nat.Prime r ∧ s<r)
    (hp : s*(∏ r∈S,r)≤z) (ha : 2^t≤u^k)
    (hb : (u^T.card)^k ≤ 2^d*(s*(∏ r∈T,r))^k)
    (hc : ∀ r∈T,r≤u)
    (ht : ∀ r∈Finset.range u,Nat.Prime r → s<r → r∈T) (hk : 0<k) (hu : 0<u) :
    t*S.card<d+(Nat.log 2 z+1)*k := by
  have hh := return_log_tail (S:=S) hc (fun r h hn=>Nat.le_of_not_lt fun hl=>
    hn (ht r (Finset.mem_range.mpr hl) (hr _ h).1 (hr _ h).2))
  have hv := Nat.mul_le_mul_left s hh
  rw [Nat.mul_left_comm s,Nat.mul_left_comm s (u^T.card)] at hv
  have hy := Nat.le_trans hv (Nat.mul_le_mul_left _ hp)
  have ht' := Nat.pow_le_pow_left hy k
  rw [Nat.mul_pow _ _ k,Nat.mul_pow (u^T.card) z k] at ht'
  have hw := Nat.pow_le_pow_left ha S.card
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul u] at hw
  have hz := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) z) hk.ne'
  have hh' := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos hu)) hb
  have hx := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ hw) ht')
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hb)
      (Nat.mul_lt_mul_of_pos_left hz hh'))
  rw [Nat.mul_right_comm (2^d),←Nat.pow_mul 2 (Nat.log 2 z).succ,←Nat.pow_add] at hx
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_mul_lt_mul_right hx)

end A211384Rounding
#print axioms A211384Rounding.return_band_tail
