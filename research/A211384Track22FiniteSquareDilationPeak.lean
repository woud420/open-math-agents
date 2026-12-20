import A211384Track22FiniteSquareDilationEither

/-!
# A low doubling quotient before the boundary at square-root scale
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

theorem Peak.odd_deletion (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    ∃ p t, IsPrime p ∧ 2<p ∧ 0<t ∧ z=p*t := by
  have hm := (h.step_resets (by omega) hb hs hf).1
  have hh := h.step_strict (by omega) hb hs hf
  by_contra he
  have hu (r : ℕ) (hr : IsPrime r) (hd : r∣z) : r=2 := by
    obtain ⟨t,ht⟩ := hd
    have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
    have := hr.large
    exact Nat.le_antisymm (Nat.le_of_not_gt fun hi=>he ⟨r,t,hr,hi,hv,ht⟩) (by omega)
  obtain ⟨p,hp,t,ht⟩ := prime_factor (by omega : 1<z)
  have := hu p hp ⟨t,ht⟩
  subst p
  have hc : cover 2 2 t := by
    intro d hd ht'
    obtain ⟨r,hr,hr'⟩ := prime_factor hd
    have he' := hu r hr (Nat.dvd_trans (Nat.dvd_trans hr' ht') ⟨2,ht.trans (Nat.mul_comm ..)⟩)
    exact .inl (he' ▸ hr')
  have ht' : 0<t := by omega
  rw [ht,←pitch twoPrime.large ht',modulus_repeated twoPrime ht' hc,Nat.one_mul] at hm
  have := gap (by omega : t≤2*t)
  omega

theorem Peak.dilation_inside (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    ∃ x, 2*x<2*q*z ∧ q*z≤x^2 ∧ Q 2 x≤Q 2 z := by
  have hq := h.pair.right.large
  have hh := lt_index hq (by omega : 0<z)
  by_cases hp : q≤z
  · exact ⟨z,by rw [Nat.mul_assoc];omega,by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ hp,
      le_rfl⟩
  obtain ⟨p,t,hp',hp'',ht,he⟩ := h.odd_deletion hz hb hs hf
  obtain ⟨hn,hc⟩ := h.joint_low hp'.large (odd_prime_not_even hp' hp'') he
  have hd := Nat.le_mul_of_pos_right q ht
  refine ⟨q*t,hn,?_,hc⟩
  rw [Nat.pow_two]
  exact Nat.mul_le_mul hd (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.odd_deletion
#print axioms A211384Rounding.Peak.dilation_inside
