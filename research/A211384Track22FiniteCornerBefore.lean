import A211384Track22FiniteCornerSum

/-!
# Only the least common multiple of earlier pair contributions is needed
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerPrior (z i j u v : Nat) :=
  CornerIndex z u ∧ CornerIndex z v ∧ u∣i ∧ v∣j ∧ u+v< i+j

def cornerBefore (p q z i j : Nat) :=
  ((cornerPairs z).filter (fun w=>w.1∣i ∧ w.2∣j ∧ w.1+w.2< i+j)).lcm
    (fun w=>cornerRaw p q z w.1 w.2)

theorem corner_before_spec (hz : 0<z) :
    cornerBefore p q z i j∣b ↔
    ∀ u v, CornerPrior z i j u v → cornerRaw p q z u v∣b := by
  constructor
  · intro hh u v hu
    apply Nat.dvd_trans _ hh
    exact Finset.dvd_lcm (Finset.mem_filter.mpr
      ⟨(corner_pairs_iff hz).mpr ⟨hu.1,hu.2.1⟩,hu.2.2⟩)
  intro hh
  apply Finset.lcm_dvd
  rintro ⟨u,v⟩ hw
  obtain ⟨hw,hv⟩ := Finset.mem_filter.mp hw
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hw
  exact hh u v ⟨hi,hj,hv⟩

theorem corner_before_raw (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerBefore p q z i j∣cornerRaw p q z i j := by
  apply (corner_before_spec hz).mpr
  rintro u v ⟨hu,hv,hd,he,_⟩
  exact corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hu.1))
    (positive (Nat.mul_pos hq hv.1))) (Nat.mul_pos (positive (Nat.mul_pos hp hi.1))
    (positive (Nat.mul_pos hq hj.1))) (Nat.mul_dvd_mul
    (divides (Nat.mul_dvd_mul_left _ hd)) (divides (Nat.mul_dvd_mul_left _ he))) (Nat.dvd_refl _)

theorem corner_cell_before (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerRaw p q z i j∣cornerNew p q z i j*cornerBefore p q z i j := by
  have ht := Nat.zero_lt_of_lt hp.large
  have hu := Nat.zero_lt_of_lt hq.large
  have hh := (corner_before_spec (p:=p) (q:=q) (i:=i) (j:=j) hz).mp (Nat.dvd_refl _)
  apply (corner_raw_spec ht hu hi hj).mpr
  apply corner_cell hp hq hz hi hj
  · intro u hv hl hd
    exact (corner_raw_spec ht hu (hi.down hv hl hd) hj).mp
      (hh _ _ ⟨hi.down hv hl hd,hj,hd,Nat.dvd_refl _,by omega⟩)
  intro v hv hl hd
  exact (corner_raw_spec ht hu hi (hj.down hv hl hd)).mp
    (hh _ _ ⟨hi,hj.down hv hl hd,Nat.dvd_refl _,hd,by omega⟩)

end A211384Rounding
#print axioms A211384Rounding.corner_before_spec
#print axioms A211384Rounding.corner_before_raw
#print axioms A211384Rounding.corner_cell_before
