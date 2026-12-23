import A211384Track22RecoverRangeBack

/-!
# The accumulated cost of the discarded remainders on a backward pass
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def backCost (n t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let i := t-(k+1)
    backCost n t u k + fee n (i+1) + (rewind n t u k - fee n (i+1)) % modulus i

theorem backCost_exact (he : ¬Earlier n) (ht : 3+k ≤ t) (hu : a t ≤ u) :
    rewind n t u k + backCost n t u k = u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := rewind_upper he (by omega : 3+k ≤ t) hu
    rw [show t-k=t-(k+1)+1 by omega] at hh
    have ha := (backStep_bound he (by omega) hh).2
    have hv := ih (by omega)
    rw [rewind,backCost]
    omega

theorem backCost_prefix (n t k u : ℕ) :
    accumulated (fee n) t k ≤ backCost n (t+k) u k := by
  induction k generalizing t with
  | zero => simp [backCost,accumulated]
  | succ k ih =>
    have ha := ih (t+1)
    have hh : accumulated (fee n) t (k+1)=fee n (t+1)+accumulated (fee n) (t+1) k := by
      unfold accumulated
      rw [Finset.sum_range_succ']
      simp [Nat.add_comm,Nat.add_left_comm]
    rw [show t+1+k=t+(k+1) by omega] at ha
    rw [hh,backCost,show t+(k+1)-(k+1)=t by omega]
    omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.backCost_exact
#print axioms A211384Rounding.LastFall.backCost_prefix
