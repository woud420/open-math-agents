import A211384Track22FiniteGreedyOriginOctFit

/-!
# The ternary side projected through five and seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 600000 in
theorem Prior.origin_oct_lift (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : OriginOct (p*x) p r s t u v w y) (he : p=5 ∨ p=7)
    (hm : a (p*x)=modulus (p*x)) (ha : a (3*(p*x))=modulus (3*(p*x))) :
    1296*a (3*(p*x))≤a (p*x-1)^5 := by
  have hp := (joint_orbit_factor o.fp).prime
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have h₇ := o.hy
  let e := (p*x).primeFactors.erase p
  have hr : r∈e := Finset.mem_erase.mpr ⟨h₁.ne',o.fr⟩
  have hs : s∈e := Finset.mem_erase.mpr ⟨by omega,o.fs⟩
  have ht : t∈e := Finset.mem_erase.mpr ⟨by omega,o.ft⟩
  have hu : u∈e := Finset.mem_erase.mpr ⟨by omega,o.fu⟩
  have hv : v∈e := Finset.mem_erase.mpr ⟨by omega,o.fv⟩
  have hw : w∈e := Finset.mem_erase.mpr ⟨by omega,o.fw⟩
  have hy : y∈e := Finset.mem_erase.mpr ⟨by omega,o.fy⟩
  have hc := joint_mild_cover hp threePrime hx hm ha
  rw [o.hset,Finset.erase_insert (by simp;omega)] at hc
  repeat rw [Finset.prod_insert (by simp;omega)] at hc
  rw [Finset.prod_singleton] at hc
  have hd := h.joint_mild_fit hx hn hp hs hv hr (by omega) (by omega) (o.mild he).1
  have hf := h.joint_mild_fit hx hn hp ht hu hs (by omega) h₄ (o.mild he).2.1
  have hg := h.joint_mild_fit hx hn hp hw hy ht (by omega) h₇ (o.mild he).2.2
  have hl {d : Nat} (hd : d∈e) (hne : d≠r) :=
    origin_sept_high hx hp hd hr (by omega) hne
  have hb := Nat.mul_lt_mul_of_pos_right (by omega : 3<p) hx
  have hh := origin_sept_below hp hr (by omega)
  unfold jointMildRise at hd hf hg hh
  exact origin_oct_main (by have := hl ht (by omega);omega : 0<a (jointMildAt x t))
    (hl hu (by omega)) (hl hv (by omega)) (hl hw (by omega))
    (by have := hl hy (by omega);omega : 1≤a (jointMildAt x y))
    (by have := hl hs (by omega);omega : 0<a (jointMildAt x s))
    (I:=a (3*x)) (le_trans hc (le_of_eq (by ac_rfl))) (term_mono (by omega)) hh hd hf hg

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_oct_lift
