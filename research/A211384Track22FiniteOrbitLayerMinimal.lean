import A211384Track22FiniteOrbitLayerSource

/-!
# Minimal divisors where an allowance for the exceptional factor fails
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_minimal (hq : IsPrime q) (hx : 0<x) (hd : a x∣d)
    (he : ¬a (q*x)∣c*d) :
    ∃ u, 0<u ∧ u∣x ∧ ¬a (q*u)∣c*d ∧ modulus (q*u)∣c*d ∧
      1<originPiece q d u := by
  classical
  have hh : ∃ u, 0<u ∧ u∣x ∧ ¬a (q*u)∣c*d :=
    ⟨x,hx,Nat.dvd_refl x,he⟩
  let u := Nat.find hh
  obtain ⟨hu,hv,ht⟩ := Nat.find_spec hh
  have hm : modulus (q*u)∣c*d := by
    apply tie_fund_mod hq hu (Nat.dvd_trans (divides hv) (Nat.dvd_trans hd (Nat.dvd_mul_left ..)))
    intro i hi hl hf
    by_contra hn
    exact Nat.find_min hh hl ⟨hi,Nat.dvd_trans hf hv,hn⟩
  refine ⟨u,hu,hv,ht,hm,?_⟩
  have hp := Nat.zero_lt_of_lt hq.large
  have hi := Nat.mul_pos hp (show 0<u from hu)
  have h₁ := origin_piece_pos hp hu d
  by_contra! hl
  apply ht
  have h₂ : originPiece q d u ∣ 1 := by
    rw [show originPiece q d u = 1 from Nat.le_antisymm hl h₁]
  rw [←multiplier_eq hi,←Nat.one_mul c]
  apply corner_strip_discount (mul_pos_of_step hi) (modulus_pos _) hm
  rw [multiplier_eq hi]
  exact h₂

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_minimal
