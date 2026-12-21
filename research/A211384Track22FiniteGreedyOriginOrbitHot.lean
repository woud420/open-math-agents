import A211384Track22FiniteGreedyOriginOrbitTrace

/-!
# A large fresh valuation is witnessed above the original baseline at an earlier multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginOrbitHot (x t w k u : Nat) :=
  0<u ∧ u∣x ∧ k+w≤(a u).factorization t ∧ t^w∣multiplier u

theorem origin_orbit_hot (ht : IsPrime t) (hx : 0<x) (hw : 0<w)
    (hh : k+(w-1)<(originBranch (originPure (t^(w-1))) x).factorization t) :
    ∃ u,OriginOrbitHot x t w k u := by
  let D := originPure (t^(w-1))
  have hs : OriginStrip D (t^(w-1)) := origin_orbit_strip _
  have hu : ∃ u,u∣x ∧ k+(w-1)<(originBranch D u).factorization t := ⟨x,Nat.dvd_refl _,hh⟩
  obtain ⟨u,⟨hd,he⟩,hm⟩ := least_of_exists hu
  have hv := Nat.pos_of_dvd_of_pos hd hx
  have hy := joint_value_dvd (hs.term hv) (positive hv) (hs.bounds hv).1 t
  refine ⟨u,hv,hd,by omega,?_⟩
  have hg : (originBranchMod D u).factorization t≤k+(w-1) := by
    apply origin_value_bound (f:=originBranch D)
    · exact fun _ hi=>hs.term ((corner_row_iff hv).mp hi).1
    intro i hi
    obtain ⟨_,hl,hd'⟩ := (corner_row_iff hv).mp hi
    exact Nat.le_of_not_lt (fun h=>hm i hl ⟨Nat.dvd_trans hd' hd,h⟩)
  have hp := prime_iff.mp ht
  rw [←origin_branch_mul,origin_value_mul (hs.pos hv) (hs.modulus hv)] at he
  unfold D originPure at he
  rw [joint_value_residual (mul_pos_of_step hv) (Nat.pow_pos hp.pos),
    Nat.factorization_pow_self hp] at he
  apply (hp.pow_dvd_iff_le_factorization (mul_pos_of_step hv).ne').mpr
  unfold D originPure at hg
  omega

theorem OriginDepth.hot {q e : Nat} (ht : IsPrime t)
    (hd : OriginDepth (originPure (t^(w-1))) (t^(w-1)) q e) (hq : 0<q)
    (hi : CornerIndex z i) (hw : 0<w) (he : e≤2)
    (hh : k+originOrbitSlack z w<(a (q*i)).factorization t) :
    ∃ u,OriginOrbitHot (q*i) t w k u := by
  have hx := Nat.mul_pos hq hi.1
  have hs := origin_orbit_strip (t^(w-1))
  have ht' := prime_iff.mp ht
  have hv := joint_value_dvd (positive hx) (Nat.mul_pos (hs.term hx)
    (Nat.pow_pos (Nat.pow_pos ht'.pos))) (hd i hi.1) t
  rw [origin_value_mul (hs.term hx) (Nat.pow_pos (Nat.pow_pos ht'.pos)),Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_pow_self ht'] at hv
  have hl := tie_log_drop hi.1 hi.2.1 hi.2.2
  have hu := Nat.mul_le_mul_right (w-1) (by omega : i.log2+1+e+1≤z.log2+3)
  rw [Nat.succ_mul] at hu
  unfold originOrbitSlack at hh
  apply origin_orbit_hot ht hx hw
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_hot
#print axioms A211384Rounding.OriginDepth.hot
