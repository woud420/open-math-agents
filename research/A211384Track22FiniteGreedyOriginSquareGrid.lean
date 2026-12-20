import A211384Track22FiniteGreedyOriginMesh

/-!
# Diagonal grid cost for repeated prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originDiagonalGrid (p z c b s : Nat) :=
  ∏ i∈originLayer z (originRadius p s),originDiagonal p z c b i

theorem origin_square_grid (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (c b s : Nat) :
    requirement p p z∣(b^(z.log2+1)*originDiagonalGrid p z c b s)^2*
      (originPurse p z (originCancel p p z c) (originRadius p s)*c) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  rw [originDiagonalGrid,originLayer,Finset.prod_filter]
  apply origin_squared_price hp hz ha
  intro i hi
  split
  · exact origin_diagonal_dvd hp.large hi (Nat.dvd_mul_left ..) b
  rename_i hv
  rw [Nat.mul_one]
  apply Nat.dvd_trans (origin_linear_level hp.large hi (Nat.dvd_refl _))
  apply origin_piece_zero hp' hi.1
  apply Nat.dvd_trans (origin_purse_covers hp' hz hi (k:=originRadius p s)
    (fun he=>hv (Finset.mem_filter.mp he).2) (originCancel p p z c))
  change originPurse p z _ _*(a z*(K p (p*z)*c))∣
    a z*(K p (p*z)*(originPurse p z _ _*c))
  rw [Nat.mul_left_comm (originPurse ..),Nat.mul_left_comm (originPurse ..)]

theorem Peak.origin_diagonal_grid (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (hb : 0<b) (he : (2*c)^4≤a (z-1))
    (hb' : ((b^(z.log2+1))^2)^4≤a (z-1)) (ho : z.primeFactors.card≤s) :
    a (z-1)<(originDiagonalGrid p z c b s^2)^4 := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt h.base
  have ht := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')
  have hm : 0<originDiagonalGrid p z c b s :=
    Finset.prod_pos (fun _ hi=>origin_diagonal_pos hp' (origin_layer_row hz' hi).1 _ _ _)
  have hs₁ := origin_square_grid hp hz' ht c b s
  have hs₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hb)
    hm)) (Nat.mul_pos (origin_purse_pos hp' hz' _ _) hc)) hs₁
  have hs₃ := le_trans (corner_slot_limit hp.large hp.large hz') hs₂
  by_contra! h₀
  have hs₄ := joint_surge_room hb' he
    (h.before.origin_purse hp h.base hv hn ho (originCancel p p z c)) h₀
  apply Nat.not_lt_of_ge _ (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 hs₃))
  apply le_trans _ hs₄
  rw [Nat.mul_pow]
  apply Nat.le_of_eq
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_diagonal_grid
