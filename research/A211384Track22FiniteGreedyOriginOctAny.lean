import A211384Track22FiniteGreedyOriginOctLimits

/-!
# Reordering the final four charges in the ternary product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 600000 in
theorem Prior.origin_oct_any (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : OriginOct (p*x) p r s t u v w y) (he : 5≤p)
    {d k i j : Nat} (hd : JointMildPair p s d r) (hf : JointMildPair p t k s)
    (hg : JointMildPair p i j t)
    (hc' : (d=v ∧ k=y ∧ i=u ∧ j=w) ∨ (d=u ∧ k=v ∧ i=w ∧ j=y) ∨
      (d=w ∧ k=v ∧ i=u ∧ j=y) ∨ (d=w ∧ k=u ∧ i=v ∧ j=y))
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

  have h₈ : d∈e ∧ k∈e ∧ i∈e ∧ j∈e ∧ s<d ∧ t<k ∧ t< i ∧ i<j ∧
      (jointMildQ p 3 x u*jointMildQ p 3 x v*jointMildQ p 3 x w*jointMildQ p 3 x y=
       jointMildQ p 3 x d*jointMildQ p 3 x k*jointMildQ p 3 x i*jointMildQ p 3 x j) := by
    rcases hc' with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      exact ⟨by assumption,by assumption,by assumption,by assumption,by omega,by omega,
        by omega,by omega,by ac_rfl⟩
  obtain ⟨hd',hk',hi',hj',hl₁,hl₂,hl₃,hl₄,heq⟩ := h₈
  have hd := h.joint_mild_fit hx hn hp hs hd' hr (by omega) hl₁ hd
  have hf := h.joint_mild_fit hx hn hp ht hk' hs (by omega) hl₂ hf
  have hg := h.joint_mild_fit hx hn hp hi' hj' ht (by omega) hl₄ hg
  have hl {d : Nat} (hd : d∈e) (hne : d≠r) :=
    origin_sept_high hx hp hd hr (by omega) hne
  have hb := Nat.mul_lt_mul_of_pos_right (by omega : 3<p) hx
  have hh := origin_sept_below hp hr (by omega)
  unfold jointMildRise at hd hf hg hh
  repeat rw [←Nat.mul_assoc] at hc
  rw [Nat.mul_assoc _ _ (jointMildQ _ _ _ y),Nat.mul_assoc _ _ (jointMildQ _ _ _ w*_),
    Nat.mul_assoc _ _ (jointMildQ _ _ _ v*_),←Nat.mul_assoc (jointMildQ _ _ _ u),
    ←Nat.mul_assoc (jointMildQ _ _ _ u*_),heq,Nat.mul_assoc 3 p x] at hc
  exact origin_oct_main (by have := hl ht (by omega);omega : 0<a (jointMildAt x t))
    (hl hk' (by omega)) (hl hd' (by omega)) (hl hi' (by omega))
    (by have := hl hj' (by omega);omega : 1≤a (jointMildAt x j))
    (by have := hl hs (by omega);omega : 0<a (jointMildAt x s))
    (I:=a (3*x)) (le_trans hc (le_of_eq (by ac_rfl))) (term_mono (by omega)) hh hd hf hg

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_oct_any
