import A211384Track22FiniteGreedyOriginBlocLink

/-!
# The opposite change in the quotient must occur on at least one side of every split
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat}

theorem origin_ask_reverse (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    residual (cofaceAsk q p z i) (cofaceFree p z i) ∣
      residual (Q q (p*i)) (Q q z) := by
  have h₀ : 0<cofaceAsk q p z i := by
    rw [←hi.complement.2.2,coface_ask_eq hq hp (Nat.zero_lt_of_lt hi.complement.1) hi.1]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp (Nat.mul_pos hq hi.1))
  rw [residual_spec h₀,coface_ask_spec hq hp hz hi.1 hi.2.2,Nat.mul_assoc q p,
    ←quot q (p*i),←quot q z,Nat.mul_mul_mul_comm]
  exact Nat.mul_dvd_mul
    ((residual_spec (q_pos hq (Nat.mul_pos hp hi.1))).mp (Nat.dvd_refl _))
    ((residual_spec (positive (Nat.mul_pos hp hi.1))).mp (Nat.dvd_refl _))

theorem origin_bloc_across (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) (he : e⊆primeRows z) (hi : i∈l) (hj : j∈e)
    (ht : IsPrime t)
    (hd : t^n∣residual (Nat.gcd (cofaceAsk q p z i) (cofaceAsk q p z j))
      (Nat.gcd (faceOld p z l) (faceOld p z e))) :
    t^n∣residual (Q q (p*i)) (Q q z) ∨ t^n∣residual (Q q (p*j)) (Q q z) := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hj' := ((prime_rows_iff hz).mp (he hj)).1
  have hd₁ : 0<faceOld p z l := face_old_pos hp hz hl
  have hd₂ : 0<faceOld p z e := face_old_pos hp hz he
  have hu : ∀ i,CornerIndex z i → 0<cofaceAsk q p z i := by
    intro i h
    rw [←h.complement.2.2,coface_ask_eq hq hp (Nat.zero_lt_of_lt h.complement.1) h.1]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp (Nat.mul_pos hq h.1))
  have h₀ := Nat.gcd_pos_of_pos_left (cofaceAsk q p z j) (hu i hi')
  have h₁ {x : Nat} (hx : x≠0) : t^n∣x ↔ n≤x.factorization t :=
    (prime_iff.mp ht).pow_dvd_iff_le_factorization hx
  have h₂ := (h₁ (Nat.pos_of_dvd_of_pos (residual_dvd ..) h₀).ne').mp hd
  rw [joint_value_residual h₀ (Nat.gcd_pos_of_pos_left _ hd₁),
    Nat.factorization_gcd (hu _ hi').ne' (hu _ hj').ne',Finsupp.inf_apply,
    Nat.factorization_gcd hd₁.ne' hd₂.ne',Finsupp.inf_apply] at h₂
  have hv := joint_value_dvd (coface_free_pos hp hi'.1) hd₁ (Finset.dvd_lcm hi) t
  have hw := joint_value_dvd (coface_free_pos hp hj'.1) hd₂ (Finset.dvd_lcm hj) t
  by_cases hc : (faceOld p z l).factorization t≤(faceOld p z e).factorization t
  · left
    apply Nat.dvd_trans _ (origin_ask_reverse hp hq hz hi')
    apply (h₁ (Nat.pos_of_dvd_of_pos (residual_dvd ..) (hu i hi')).ne').mpr
    rw [joint_value_residual (hu i hi') (coface_free_pos hp hi'.1)]
    omega
  right
  apply Nat.dvd_trans _ (origin_ask_reverse hp hq hz hj')
  apply (h₁ (Nat.pos_of_dvd_of_pos (residual_dvd ..) (hu j hj')).ne').mpr
  rw [joint_value_residual (hu j hj') (coface_free_pos hp hj'.1)]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_bloc_across
#print axioms A211384Rounding.origin_ask_reverse
