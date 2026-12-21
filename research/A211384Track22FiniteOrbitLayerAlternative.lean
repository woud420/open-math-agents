import A211384Track22FiniteOrbitLayerRun

/-!
# A large residual requires a large piece or repeated appearances of the same prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_alternative (hq : IsPrime q) (hx : 0<x) (hd : a x∣d)
    (hh : 0<d) (he : ¬a (q*x)∣(Nat.factorial b)^k*d) :
    (∃ i, 0< i ∧ i∣x ∧ b<originPiece q d i) ∨
    (∃ t, IsPrime t ∧ t≤b ∧
      orbitLayerRun q d t ((Nat.factorial b).factorization t) (k+1) x) := by
  by_cases hm : ∃ i, 0< i ∧ i∣x ∧ b<originPiece q d i
  · exact .inl hm
  push Not at hm
  have hp := Nat.zero_lt_of_lt hq.large
  have hb := Nat.factorial_pos b
  rw [←Nat.factorization_prime_le_iff_dvd (positive (Nat.mul_pos hp hx)).ne'
    (Nat.mul_pos (Nat.pow_pos hb) hh).ne'] at he
  push Not at he
  obtain ⟨t,ht,hl⟩ := he
  rw [joint_value_mul (Nat.pow_pos hb) hh,joint_value_pow,Nat.add_comm] at hl
  have hv := orbit_layer_run hq hx hd hh (prime_iff.mpr ht) hb
    (fun i hi hi' => Nat.dvd_factorial (origin_piece_pos hp hi _) (hm i hi hi')) hl
  refine .inr ⟨t,prime_iff.mpr ht,?_,hv⟩
  rw [orbitLayerRun] at hv
  obtain ⟨u,hu,hv,hf,_⟩ := hv
  exact le_trans (Nat.le_of_dvd (origin_piece_pos hp hu _) hf) (hm u hu hv)

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_alternative
