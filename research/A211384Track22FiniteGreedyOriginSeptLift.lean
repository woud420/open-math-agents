import A211384Track22FiniteGreedyOriginSeptPair

/-!
# A fifth-power bound from six terms in the lifted modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_sept_below (hp : IsPrime p)
    (hi : i∈(p*x).primeFactors.erase p) (hi' : 3< i) :
    jointMildRise p x i≤a (p*x-1) := by
  have hr' := Nat.mul_lt_mul_of_pos_right hi' (joint_mild_x hp hi).2.2
  rw [Nat.mul_div_cancel' (joint_mild_x hp hi).2.1] at hr'
  unfold jointMildRise jointMildQ jointMildAt
  rw [quot]
  exact term_mono (by have := Nat.mul_lt_mul_of_pos_left hr' (Nat.zero_lt_of_lt hp.large);omega)

theorem origin_sept_high (hx : 0<x) (hp : IsPrime p)
    (hi : i∈(p*x).primeFactors.erase p) (hj : j∈(p*x).primeFactors.erase p)
    (hj' : 5≤j) (he : i≠j) :
    11≤a (jointMildAt x i) := by
  obtain ⟨hi₀,hi₁,_⟩ := joint_mild_x hp hi
  obtain ⟨hj₀,hj₁,_⟩ := joint_mild_x hp hj
  have hh := joint_mild_div hi₁ hj₁ hi₀ hj₀ he hx
  unfold jointMildAt
  have := above (by omega : 1<3*(x/i))
  omega

set_option maxHeartbeats 600000 in
theorem Prior.origin_sept_lift (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : OriginSept (p*x) p r s t u v w) (he : p=5 ∨ p=7)
    (hm : a (p*x)=modulus (p*x)) (ha : a (3*(p*x))=modulus (3*(p*x))) :
    1296*a (3*(p*x))≤a (p*x-1)^5 := by
  have hp := (joint_orbit_factor o.fp).prime
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  let e := (p*x).primeFactors.erase p
  have hr : r∈e := Finset.mem_erase.mpr ⟨h₁.ne',o.fr⟩
  have hs : s∈e := Finset.mem_erase.mpr ⟨by omega,o.fs⟩
  have ht : t∈e := Finset.mem_erase.mpr ⟨by omega,o.ft⟩
  have hu : u∈e := Finset.mem_erase.mpr ⟨by omega,o.fu⟩
  have hv : v∈e := Finset.mem_erase.mpr ⟨by omega,o.fv⟩
  have hw : w∈e := Finset.mem_erase.mpr ⟨by omega,o.fw⟩
  have hc := joint_mild_cover hp threePrime hx hm ha
  rw [o.hset,Finset.erase_insert (by simp;omega)] at hc
  repeat rw [Finset.prod_insert (by simp;omega)] at hc
  rw [Finset.prod_singleton] at hc
  have hd := h.joint_mild_fit hx hn hp hs hv hr (by omega) (by omega) (o.mild he).1
  have hf := h.joint_mild_fit hx hn hp ht hu hs (by omega) h₄ (o.mild he).2
  have hl {d : Nat} (hd : d∈e) (hne : d≠r) :=
    origin_sept_high hx hp hd hr (by omega) hne
  have hb := Nat.mul_lt_mul_of_pos_right (by omega : 3<p) hx
  have hh := origin_sept_below hp hr (by omega)
  have h₇ := le_trans (Nat.le_mul_of_pos_right (jointMildQ p 3 x w)
    (positive (by have := (joint_mild_at hx (joint_mild_x hp hw).2.1).1;omega :
      0<jointMildAt x w))) (origin_sept_below hp hw (by omega))
  unfold jointMildRise at hd hf hh
  exact origin_sept_main (hl ht (by omega)) (hl hu (by omega)) (hl hv (by omega))
    (by have := hl hs (by omega);omega : 0<a (jointMildAt x s))
    (H:=a (3*x)) (le_trans hc (le_of_eq (by ac_rfl))) (term_mono (by omega)) hh hd hf h₇

end A211384Rounding
#print axioms A211384Rounding.origin_sept_below
#print axioms A211384Rounding.origin_sept_high
#print axioms A211384Rounding.Prior.origin_sept_lift
