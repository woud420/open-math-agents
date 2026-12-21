import A211384Track22FiniteGreedyOriginOctLast

/-!
# The extra factor needed for the final ternary pairing fits in the first term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_oct_finish {A B C D E F G H I R S T U V W L Y : Nat}
    (ht : 0<T) (hu : 11≤U) (hv : 11≤V) (hw : 11≤W) (hl : 1≤L) (hs : 0<S)
    (ha : A≤B*C*D*E*F*G*H*I) (hb : I*S≤Y*T) (hc : B*R≤Y)
    (hd : C*S*(F*V)≤Y*R) (he : D*T*(E*U)≤Y*S) (hf : G*W*(H*L)≤Y*S) :
    1296*A≤Y^5 := by
  have h₁ : 1296≤U*V*W*L := le_trans (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw) hl)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hd he) (Nat.mul_le_mul hf hb)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hs ht) hs)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ ha))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left B h₂)
    (le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul_right (Y*Y*Y*Y*S*S*T) hc) (le_of_eq (by ring)))))

set_option maxHeartbeats 600000 in
theorem Prior.origin_oct_finish (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : OriginOct (p*x) p r s t u v w y) (he : p=13) (h₀ : r=17 ∧ s=19 ∧ t=23 ∧ u=29 ∧ v=31 ∧ w=37 ∧ 41≤y)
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


  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hy'⟩ := h₀
  subst p
  have hd := h.joint_mild_fit hx hn hp hs hy hr (by omega) (by omega) ⟨13,6,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  have hf := h.joint_mild_fit hx hn hp ht hw hs (by omega) (by omega) ⟨11,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  have hg := h.joint_mild_fit hx hn hp hu hv hs (by omega) (by omega) ⟨9,8,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  have hl {d : Nat} (hd : d∈e) (hne : d≠17) :=
    origin_sept_high hx hp hd hr (by omega) hne
  have hh := origin_sept_below hp hr (by omega)
  have hb : a (3*x)*a (jointMildAt x 19)≤a (13*x-1)*a (jointMildAt x 23) := by
    have h₈ := (joint_mild_at hx (joint_mild_x hp ht).2.1)
    have h₉ := (joint_mild_at hx (joint_mild_x hp hs).2.1)
    exact le_trans (Nat.mul_le_mul (term_mono h₈.2.ge)
      (term_mono (show jointMildAt x 19≤2*jointMildAt x 23 by omega)))
      (le_trans (h.product (by decide) (by decide) h₈.1 (.inl (by decide)) (by omega))
        (Nat.mul_le_mul_right _ (term_mono (by omega))))
  unfold jointMildRise at hd hf hg hh
  exact A211384Rounding.origin_oct_finish
    (by have := hl ht (by omega);omega : 0<a (jointMildAt x 23))
    (hl hw (by omega)) (hl hy (by omega)) (hl hu (by omega))
    (by have := hl hv (by omega);omega : 1≤a (jointMildAt x 31))
    (by have := hl hs (by omega);omega : 0<a (jointMildAt x 19))
    (I:=a (3*x)) (le_trans hc (le_of_eq (by ac_rfl))) hb hh hd hf hg

end A211384Rounding
#print axioms A211384Rounding.origin_oct_finish
#print axioms A211384Rounding.Prior.origin_oct_finish
