import A211384Track22FiniteCofacePairInput

/-!
# The full prefix yields the modulus without any reset hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem pair_before_full (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) :
    pairBefore r s x x=modulus (r*(s*x)) := by
  have hr' := Nat.zero_lt_of_lt hr.large
  have hs' := Nat.zero_lt_of_lt hs.large
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · rw [Nat.mul_left_comm]
      exact in_modulus hs.large (Nat.mul_pos hr' hx)
    rw [faceTop,←pitch hr.large (Nat.mul_pos hs' hx)]
    apply Nat.mul_dvd_mul_right
    apply (face_after_spec hr' hs' hx).mpr
    intro j hj _
    exact (coface_ask_spec hs' hr' hx hj.1 hj.2.2).mp
      (coface_ask_dvd hs' hr.large hx hj.1 hj.2.1 hj.2.2)
  rw [Nat.mul_left_comm]
  apply tie_fund_mod hs (Nat.mul_pos hr' hx) (Nat.dvd_lcm_left ..)
  intro j hj hl hd
  apply Nat.dvd_trans _ (Nat.dvd_lcm_right ..)
  by_cases he : r∣j
  · obtain ⟨k,rfl⟩ := he
    have hk := Nat.pos_of_mul_pos_left hj
    have hv := (face_after_spec hr' hs' hx).mp (Nat.dvd_refl (faceAfter r s x x)) k
      ⟨hk,Nat.lt_of_mul_lt_mul_left hl,Nat.dvd_of_mul_dvd_mul_left hr' hd⟩
      (Nat.lt_of_mul_lt_mul_left hl)
    rw [Nat.mul_assoc s r] at hv
    exact hv
  have hv : j∣x := (hr.coprime_of_not_dvd he).symm.dvd_of_dvd_mul_left hd
  exact Nat.dvd_mul_left_of_dvd (divides (Nat.mul_dvd_mul_left _ hv)) _

theorem pair_inputs_mul (hr : 0<r) (hs : 0<s) (hx : 0<x) (n : Nat) :
    pairInputs r s x n*L r s x=pairBefore r s x n := by
  induction n with
  | zero => simp [pairInputs,L,pairBefore,faceTop,faceAfter,faceNext,face_empty]
  | succ i ih =>
    by_cases hi : CornerIndex x i
    · have hh : i∉facePrefix x i := fun he=>Nat.lt_irrefl _ ((face_mem hx).mp he).2
      have hl : pairInputs r s x (i+1)=pairInput r s x i*pairInputs r s x i := by
        rw [pairInputs,face_prefix_step hx hi,Finset.prod_insert hh];rfl
      rw [hl,Nat.mul_assoc,ih,pair_input_mul hr hs hx hi]
    unfold pairInputs pairBefore faceTop faceAfter
    rw [face_prefix_skip hx hi]
    exact ih

end A211384Rounding
#print axioms A211384Rounding.pair_before_full
#print axioms A211384Rounding.pair_inputs_mul
