import A211384Track22FiniteGreedyOriginSurgeFamily

/-!
# Tracking a given prime power through the full length of the multiplier chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originScaledExponent (t b x n : Nat) :=
  (Nat.lcmUpto b).factorization t + (n-1)/(x.log2+2) + 1

theorem origin_scale_room (x t b : Nat) (hn : 0<n) :
    (x.log2+2)*(originScaledExponent t b x n-1)<(x.log2+2)*(Nat.lcmUpto b).factorization t+n ∧
    n≤(x.log2+2)*originScaledExponent t b x n := by
  unfold originScaledExponent
  rw [Nat.add_sub_cancel,Nat.mul_add]
  have hv := Nat.mul_div_le (n-1) (x.log2+2)
  have hu := Nat.mod_lt (n-1) (by omega : 0<x.log2+2)
  have hw := Nat.mod_add_div (n-1) (x.log2+2)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem origin_scale_large (x b n : Nat) (ht : IsPrime t) :
    b<t^originScaledExponent t b x n := by
  by_contra! he
  have hv := tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) he
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.lcmUpto_pos b).ne',originScaledExponent] at hv
  exact Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right ..)) hv

def OriginRisingSupply (p x t k w u : Nat) :=
  0<u ∧ u∣x ∧ (a x).factorization t + k + w ≤ (a (p*u)).factorization t ∧
    t^w∣multiplier (p*u) ∧ t^w∣cofaceFree p x u

theorem origin_surge_supply (hp : IsPrime p) (hx : 0<x) (ht : IsPrime t)
    (hw : 0<w) (he : k + (x.log2+2)*(w-1) < (Q p x).factorization t) :
    ∃ u,OriginRisingSupply p x t k w u := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : (a x).factorization t + k + (w-1) + (x.log2+1)*(w-1) <
      (a (p*x)).factorization t := by
    rw [←quot p x,origin_value_mul (q_pos hp' hx) (positive hx)]
    rw [show (x.log2+2)*(w-1)=(x.log2+1)*(w-1)+(w-1) by ring] at he
    omega
  obtain ⟨u,hu,hd,hh,hy⟩ := origin_raised_supply hp hx t _ _ (by omega) hv
  refine ⟨u,hu,hd,by omega,?_,?_⟩
  · rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step (Nat.mul_pos hp' hu)).ne']
    omega
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (coface_free_pos hp' hu).ne',
    cofaceFree,joint_value_residual (positive (Nat.mul_pos hp' hu)) (positive hx)]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_scale_room
#print axioms A211384Rounding.origin_surge_supply
