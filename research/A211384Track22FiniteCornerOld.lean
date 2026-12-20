import A211384Track22FiniteCornerBefore

/-!
# The common part inherited from smaller indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_old_piece (hp : IsPrime p) (hq : 1<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    modulus (p*i)*a (q*j)∣cornerBefore p q z i j*cornerBase p q z := by
  have hp' := hp.large
  apply corner_step_left hp hq hz hi.1 hi.2.2 hj.1 hj.2.2
  intro u hu hl hd
  apply (corner_raw_spec (by omega) (by omega) (hi.down hu hl hd) hj).mp
  exact (corner_before_spec hz).mp (Nat.dvd_refl _) _ _
    ⟨hi.down hu hl hd,hj,hd,Nat.dvd_refl _,by omega⟩

theorem corner_before_swap (hz : 0<z) :
    cornerBefore p q z i j=cornerBefore q p z j i := by
  have hv {p q i j : Nat} : cornerBefore p q z i j∣cornerBefore q p z j i := by
    apply (corner_before_spec hz).mpr
    rintro u v ⟨hu,hv,h₁,h₂,h₃⟩
    have he := (corner_before_spec (p:=q) (q:=p) (i:=j) (j:=i) hz).mp
      (Nat.dvd_refl _) v u ⟨hv,hu,h₂,h₁,by omega⟩
    rwa [cornerRaw,Nat.mul_comm (a (q*v)),Nat.mul_comm q p] at he
  exact Nat.dvd_antisymm hv hv

theorem corner_old_before (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerOld p q z i j∣cornerBefore p q z i j*cornerBase p q z := by
  have hv := corner_old_piece hq hp.large hz hj hi
  rw [corner_before_swap hz,corner_base_swap,Nat.mul_comm (modulus _)] at hv
  exact Nat.lcm_dvd (Nat.dvd_mul_left ..) (Nat.lcm_dvd
    (corner_old_piece hp hq.large hz hi hj) hv)

end A211384Rounding
#print axioms A211384Rounding.corner_old_piece
#print axioms A211384Rounding.corner_before_swap
#print axioms A211384Rounding.corner_old_before
