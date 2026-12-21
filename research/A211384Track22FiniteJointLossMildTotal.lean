import A211384Track22FiniteJointLossMildFit

/-!
# The fourth power ceiling for small projected pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild_aux {A B C D E F H R S T U V Y : Nat} (ht : 3≤T) (hu : 3≤U)
    (hv : 3≤V) (hs : 0<S) (ha : A≤B*C*D*E*F*H) (hb : H≤Y) (hc : B*R≤Y)
    (hd : C*S*(F*V)≤Y*R) (he : D*T*(E*U)≤Y*S) :
    14*A≤Y^4 := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul ht hu) hv
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hd he) hb
  apply Nat.le_of_mul_le_mul_right _ hs
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans (by decide) h₁) ha))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left B h₂)
    (le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul_right (Y*Y*Y*S) hc) (le_of_eq (by ring)))))

theorem Prior.joint_mild_total (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : JointOrbit (p*x) p r s t u v) (he : p=5 ∨ p=7)
    (hm : a (p*x)=modulus (p*x)) (ha : a (3*(p*x))=modulus (3*(p*x))) :
    14*a (3*(p*x))≤a (p*x-1)^4 := by
  have hp := (joint_orbit_factor o.fp).prime
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  let e := (p*x).primeFactors.erase p
  have hr : r∈e := Finset.mem_erase.mpr ⟨h₁.ne',o.fr⟩
  have hs : s∈e := Finset.mem_erase.mpr ⟨by omega,o.fs⟩
  have ht : t∈e := Finset.mem_erase.mpr ⟨by omega,o.ft⟩
  have hu : u∈e := Finset.mem_erase.mpr ⟨by omega,o.fu⟩
  have hv : v∈e := Finset.mem_erase.mpr ⟨by omega,o.fv⟩
  have hc := joint_mild_cover hp threePrime hx hm ha
  rw [o.hset,Finset.erase_insert (by simp;omega)] at hc
  repeat rw [Finset.prod_insert (by simp;omega)] at hc
  rw [Finset.prod_singleton] at hc
  have hd := h.joint_mild_fit hx hn hp hs hv hr (by omega) (by omega) (o.mild he).1
  have hf := h.joint_mild_fit hx hn hp ht hu hs (by omega) h₄ (o.mild he).2
  have hl {d : Nat} (hd : d∈e) : 3≤a (jointMildAt x d) := by
    have := (joint_mild_at hx (joint_mild_x hp hd).2.1).1
    exact le_trans (by decide : 3≤a 2) (term_mono (by omega))
  have hb := Nat.mul_lt_mul_of_pos_right (by omega : 3<p) hx
  have hr' := Nat.mul_lt_mul_of_pos_right (by omega : 3<r) (joint_mild_x hp hr).2.2
  rw [Nat.mul_div_cancel' (joint_mild_x hp hr).2.1] at hr'
  have hh : jointMildRise p x r≤a (p*x-1) := by
    unfold jointMildRise jointMildQ jointMildAt
    rw [quot]
    exact term_mono (by have := Nat.mul_lt_mul_of_pos_left hr' (by omega : 0<p);omega)
  unfold jointMildRise at hd hf hh
  exact joint_mild_aux (hl ht) (hl hu) (hl hv) (by have := hl hs;omega : 0<a (jointMildAt x s))
    (H:=a (3*x)) (le_trans hc (le_of_eq (by ac_rfl))) (term_mono (by omega)) hh hd hf

end A211384Rounding
#print axioms A211384Rounding.joint_mild_aux
#print axioms A211384Rounding.Prior.joint_mild_total
