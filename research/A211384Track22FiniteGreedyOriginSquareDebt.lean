import A211384Track22FiniteGreedyOriginSquareCost

/-!
# One dimensional width suffices for the repeated side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_square_debt (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (c b s : Nat) :
    requirement p p z∣(b^(z.log2+1)*originDiagonalMass p z c b s)^2*
      (originStorage p p z c b s*c) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [originDiagonalMass,originShallow,originClose,Finset.prod_filter]
  apply origin_squared_price hp hz ha
  intro i hi
  have hd := origin_linear_level hp.large hi (Nat.dvd_mul_left c (originStorage p p z c b s))
  split
  · exact origin_diagonal_dvd hp.large hi (Nat.dvd_mul_left ..) b
  rename_i hv
  rw [Nat.mul_one]
  by_cases hh : i∈originActive p z (originCancel p p z c) b
  · have hu : i∈originDeep p z (originCancel p p z c) b (originRadius p s) :=
      Finset.mem_filter.mpr ⟨hh,Nat.le_of_not_lt (fun h=>hv ⟨hh,h⟩)⟩
    have hm := origin_pool_covers hp' (fun _ hh=>origin_deep_row hz hh) hu (originCancel p p z c)
    apply Nat.dvd_trans (origin_linear_level hp.large hi (Nat.dvd_refl _))
    apply origin_piece_zero hp' hi.1
    apply Nat.dvd_trans hm
    change originStorage p p z c b s*(a z*(K p (p*z)*c))∣
      a z*(K p (p*z)*(originStorage p p z c b s*c))
    rw [Nat.mul_left_comm (originStorage ..),Nat.mul_left_comm (originStorage ..)]
  exact Nat.dvd_trans hd (of_not_not (fun h=>hh (Finset.mem_filter.mpr
    ⟨(corner_row_iff hz).mpr hi,h⟩)))

theorem Prior.origin_square_small (h : Prior n) (hn : z≤n) (hz : 1<z)
    (hh : 40≤jointBits z) (hz' : 4≤z) :
    ((originCommonPair z^(z.log2+1))^2)^4≤a (z-1) := by
  have hv := (Nat.le_log2 (by omega : z≠0)).mpr (show 2^2≤z by omega)
  rw [←Nat.pow_mul]
  exact le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.lcmUpto_pos _)
    (by omega)) _) (h.origin_small_pair hn hz hh)

end A211384Rounding
#print axioms A211384Rounding.origin_square_debt
#print axioms A211384Rounding.Prior.origin_square_small
