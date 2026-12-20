import A211384Track22FiniteGreedyOriginBox

/-!
# One charge per prime suffices for all deletions with an oversized prime-power component
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPocket (p z d k r : Nat) :=
  if r^originDigit r k∣z then originTerm p z d (z/r^originDigit r k) else 1

def originPurse (p z d k : Nat) := ∏ r∈z.primeFactors,originPocket p z d k r

theorem origin_purse_pos (hp : 0<p) (hz : 0<z) (d k : Nat) : 0<originPurse p z d k := by
  apply Finset.prod_pos
  intro r hr
  have hv := (Nat.mem_primeFactors.mp hr).1.pos
  unfold originPocket
  split
  · rename_i hh
    exact origin_term_pos hp (Nat.div_pos (Nat.le_of_dvd hz hh) (Nat.pow_pos hv))
  decide

theorem origin_purse_covers (hp : 0<p) (hz : 0<z) (hi : CornerIndex z i)
    (he : i∉originLayer z k) (d : Nat) :
    a (p*i)∣originPurse p z d k*(a z*d) := by
  obtain ⟨r,hr,hh⟩ := origin_layer_missing hz hi he
  have hv := Nat.dvd_trans hh hi.complement.2.1
  have hu := (Nat.dvd_div_iff_mul_dvd hv).mpr
    (Nat.dvd_trans (Nat.mul_dvd_mul_right hh i) (dvd_of_eq hi.complement.2.2))
  have ht := Nat.div_pos (Nat.le_of_dvd hz hv)
    (Nat.pow_pos (Nat.mem_primeFactors.mp hr).1.pos)
  apply (residual_spec (positive (Nat.mul_pos hp hi.1))).mp
  rw [residual_cancel (positive (Nat.mul_pos hp hi.1))]
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (originPocket p z d k) hr)
  rw [originPocket,if_pos hv]
  exact origin_term_dvd hp hi.1 ht hu _ _

theorem origin_radius_large (hp : 0<p) (hs : 0<s) : 1<originRadius p s := by
  have hv := Nat.one_lt_pow (by omega : 4*s≠0) (by omega : 1<2*p+1)
  exact Nat.one_lt_pow (by decide) hv

theorem Prior.origin_purse (h : Prior n) (hp : IsPrime p) (hz : 1<z)
    (hn : z≤n) (hc : ¬Nat.Prime z) (hs : z.primeFactors.card≤s) (d : Nat) :
    originPurse p z d (originRadius p s)^4≤a (z-1) := by
  have hy := positive (by omega : 0<z-1)
  have hv := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  apply origin_product_capacity hs hy
  intro r hr
  have hu := (Nat.mem_primeFactors.mp hr).1.one_lt
  have ht := lt_of_lt_of_le (origin_radius_large (Nat.zero_lt_of_lt hp.large)
    (lt_of_lt_of_le hv hs)) (origin_digit hu (originRadius p s))
  unfold originPocket
  split
  · rename_i he
    have hd := origin_digit hu (originRadius p s)
    have hh := Nat.mul_le_mul_right (z/r^originDigit r (originRadius p s)) hd
    rw [Nat.mul_div_cancel' he] at hh
    exact h.origin_distant hp hz hn hc
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) he) (by omega),
        Nat.div_lt_self (by omega) ht,Nat.div_dvd_of_dvd he⟩ hh _
  rw [one_pow]
  exact hy

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_purse
#print axioms A211384Rounding.origin_purse_covers
