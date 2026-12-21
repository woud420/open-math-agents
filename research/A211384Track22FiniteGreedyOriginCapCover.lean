import A211384Track22FiniteGreedyOriginCapTwo

/-!
# The missing base term when the repeated prime is omitted has a recycled divisor of square-root size
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCapsLcm (p z q : Nat) := (originCaps p z).lcm (originLeaf q)
def originCapsGap (p z : Nat) := residual (a z) (originCapsLcm p z 1)

theorem origin_caps_lcm_pos (hz : 0<z) (p : Nat) (hq : 0<q) : 0<originCapsLcm p z q :=
  origin_leaf_exact_pos hq (fun _ hj=>((origin_caps_iff hz).mp hj).1.1.1)

theorem origin_caps_gap_pos (hz : 0<z) (p : Nat) : 0<originCapsGap p z :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive hz)

theorem origin_caps_gap_eq (hz : 0<z) (p : Nat) :
    originCapsGap p z*originCapsLcm p z 1 = a z := by
  have hv : originCapsLcm p z 1∣a z := by
    apply Finset.lcm_dvd
    intro i hi
    rw [originLeaf,Nat.one_mul]
    exact divides ((origin_caps_iff hz).mp hi).1.1.2.2
  rw [originCapsGap,rise_residual_lcm (positive hz)]
  exact Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_refl _) hv) (Nat.dvd_lcm_left ..)

theorem origin_caps_miss (hp : IsPrime p) (hz : 0<z)
    (ha : a z=modulus z) (he : ∀ i,z=p*i → a i∣b*originCapsLcm p z 1) :
    originCapsGap p z∣b := by
  rw [originCapsGap,residual_spec (positive hz),ha]
  apply (part_spec ..).mpr
  intro u hu hl hd
  obtain ⟨i,hi,hm⟩ := prime_cut_above (show CornerIndex z u from ⟨hu,hl,hd⟩)
  apply Nat.dvd_trans (divides hm)
  by_cases hn : p∣z/i
  · apply he
    rw [(hi.2.factors p hn).resolve_left (Nat.ne_of_gt hp.large),hi.1.complement.2.2]
  apply Nat.dvd_mul_left_of_dvd
  have hv := Finset.dvd_lcm (f:=originLeaf 1) ((origin_caps_iff hz).mpr ⟨hi,hn⟩)
  rwa [originLeaf,Nat.one_mul] at hv

theorem origin_caps_omit (hp : IsPrime p) (hz : 0<z) (ha : a z=modulus z)
    (hl : 2≤(originCaps p z).card) (he : z=p*x) :
    ∃ u,0<u ∧ u∣x ∧ x≤u^2 ∧ originCapsGap p z*a u∣a x := by
  obtain ⟨i,hi,hh⟩ := origin_caps_small_prime hp hz he hl
  have hv := (origin_caps_iff hz).mp hi
  have hd : z/i∣x := (hp.coprime_of_not_dvd hv.2).symm.dvd_of_dvd_mul_left
    (by rw [←he];exact hv.1.1.complement.2.1)
  obtain ⟨u,hu⟩ := hd
  have hm : i=p*u := Nat.mul_left_cancel (Nat.zero_lt_of_lt hv.1.2.large)
    (by rw [hv.1.1.complement.2.2];conv => lhs; rw [he,hu,Nat.mul_left_comm])
  have hu' : 0<u := Nat.pos_of_mul_pos_left (hm ▸ hv.1.1.1)
  have hd' : u∣x := by rw [hu];exact Nat.dvd_mul_left ..
  have hc : a u∣originCapsLcm p z 1 := by
    apply Nat.dvd_trans _ (Finset.dvd_lcm (f:=originLeaf 1) hi)
    rw [originLeaf,Nat.one_mul,hm]
    exact divides (Nat.dvd_mul_left ..)
  refine ⟨u,hu',hd',?_,?_⟩
  · rw [pow_two,hu]
    rw [pow_two,hu] at hh
    exact Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left hh (Nat.zero_lt_of_lt hv.1.2.large))
  obtain ⟨c,hc'⟩ := divides hd'
  have hc'' : originCapsGap p z∣c := by
    apply origin_caps_miss hp hz ha
    intro j hj
    rw [Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) (hj.symm.trans he),hc',Nat.mul_comm]
    exact Nat.mul_dvd_mul_left _ hc
  rw [hc',Nat.mul_comm (a u)]
  exact Nat.mul_dvd_mul_right hc'' _

end A211384Rounding
#print axioms A211384Rounding.origin_caps_gap_eq
#print axioms A211384Rounding.origin_caps_omit
