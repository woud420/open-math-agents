import A211384Track22FiniteCofaceReflectExtract

/-!
# A pair of earlier multipliers must share a prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReflectPair (q r x b : Nat) :=
  ∃ i j t k, 0< i ∧ i∣x ∧ 0<j ∧ j<x ∧ j∣x ∧ IsPrime t ∧
    0<k ∧ ¬t^k∣b ∧ t^k∣originPiece q (a x) i ∧ t^k∣originPiece r (a x) j

theorem reflect_pair (hq : IsPrime q) (hr : IsPrime r) (hl : r<q) (hx : 0<x)
    (hn : x≤2^n) (he : a (r*x)=modulus (r*x)) (hy : a (r*x-1)^2<a (r*x))
    (hb : 0<b) (hf : cofaceFree q (r*x) x*b^(n+1)≤a (r*x-1)) :
    ReflectPair q r x b := by
  have hv := reflect_common_value hq hr hl hx hn he hy
  have hq' := Nat.zero_lt_of_lt hq.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hg := Nat.gcd_pos_of_pos_left (reflectPool r x) (reflect_pool_pos (x:=x) hq')
  obtain ⟨t,k,ht,hk,hd,ha⟩ := corner_factor hg hb fun h=>Nat.not_lt_of_ge
    (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hb h) (n+1))) hf) hv
  obtain ⟨i,hi,hi',hu⟩ := reflect_pool_extract hq' ht hk
    (Nat.dvd_trans hd (Nat.gcd_dvd_left ..))
  obtain ⟨j,hj,hj',hw⟩ := reflect_pool_extract hr' ht hk
    (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
  refine ⟨i,j,t,k,hi,hi',hj,?_,hj',ht,hk,ha,hu,hw⟩
  apply lt_of_le_of_ne (Nat.le_of_dvd hx hj')
  intro heq
  subst j
  have hm : multiplier (r*x)=1 := by
    apply Nat.eq_of_mul_eq_mul_right (modulus_pos (r*x))
    rw [multiplier_eq (Nat.mul_pos hr' hx),Nat.one_mul,he]
  exact ha (Nat.dvd_trans (Nat.dvd_trans hw (Nat.gcd_dvd_right ..))
    (by rw [hm];exact one_dvd _))

end A211384Rounding
#print axioms A211384Rounding.reflect_pair
