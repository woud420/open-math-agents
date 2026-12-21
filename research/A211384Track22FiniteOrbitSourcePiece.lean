import A211384Track22FiniteOrbitSourceEdge

/-!
# Incomparable sources on coprime extensions of one base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_source_piece (hq : IsPrime q) (hz : 0<z) (hy : y∣z)
    (hu : 0<u) (hd : u∣y) (hb : ¬originPiece q (a z) u∣Nat.lcmUpto b) :
    CornerIndex z u ∧ b<multiplier (q*u) ∧ ¬a (q*u)∣a z ∨ u=z := by
  have hp := Nat.zero_lt_of_lt hq.large
  have hh := Nat.dvd_trans hd hy
  have he := Nat.le_of_dvd hz hh
  rcases he.eq_or_lt with rfl|hl
  · exact .inr rfl
  refine .inl ⟨⟨hu,hl,hh⟩,?_,fun h=>hb (origin_piece_zero hp hu h _)⟩
  by_contra! hm
  exact hb (Nat.dvd_trans (Nat.gcd_dvd_right ..)
    (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨mul_pos_of_step (Nat.mul_pos hp hu),hm⟩)))

theorem orbit_source_apart (hr : Nat.Coprime r s) (hd : u∣r*x)
    (he : v∣s*x) (hn : ¬u∣x) : ¬u∣v := by
  intro h
  have hv := Nat.dvd_gcd hd (Nat.dvd_trans h he)
  rw [Nat.gcd_mul_right,hr.gcd_eq_one,Nat.one_mul] at hv
  exact hn hv

end A211384Rounding
#print axioms A211384Rounding.orbit_source_piece
#print axioms A211384Rounding.orbit_source_apart
