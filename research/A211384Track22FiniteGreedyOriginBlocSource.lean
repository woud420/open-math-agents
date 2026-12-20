import A211384Track22FiniteGreedyOriginBlocTag

/-!
# An earlier greedy multiplier for every independent private contribution
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {C : Nat → Nat}

def originRowTag (p q z : Nat) := originTag (cofaceFree p z) (cofaceAsk q p z)

def OriginTagged (p q z b : Nat) (l : Finset Nat) (i : Nat) :=
  ∃ u t n,0<u ∧ u∣i ∧ (∀ j∈l, j≠i → ¬u∣j) ∧ IsPrime t ∧ 0<n ∧ b<t^n ∧
    t^n∣multiplier (p*u) ∧ t^n∣originRowTag p q z l i

theorem origin_tag_source (hp : IsPrime p) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l)
    (ht : Nat.lcmUpto b^(z.log2+1)<originRowTag p q z l i) : OriginTagged p q z b l i := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hp' := Nat.zero_lt_of_lt hp.large
  let v := originRear (cofaceFree p z) (cofaceAsk q p z) l i
  let y := a z*v
  have he : originRowTag p q z l i=residual (a (p*i)) y := by
    rw [originRowTag,origin_tag_eq (coface_free_pos hp' hi'.1)]
    exact (residual_cancel (positive (Nat.mul_pos hp' hi'.1))).symm
  have hv : ∃ u,0<u ∧ u∣i ∧ ¬originPiece p y u∣Nat.lcmUpto b := by
    by_contra! hn
    have hd := origin_chain_pay hp hi'.1 (Nat.lt_trans hi'.2.1 Nat.lt_log2_self)
      (Nat.dvd_mul_right_of_dvd (divides hi'.2.2) v) hn
    rw [he] at ht
    exact Nat.not_le_of_gt ht (Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos _))
      ((residual_spec (positive (Nat.mul_pos hp' hi'.1))).mpr hd))
  obtain ⟨u,hu,hd,hn⟩ := hv
  obtain ⟨t,n,ht,hk,hb,hh⟩ := origin_prime (origin_piece_pos hp' hu _) hn
  have hy := Nat.dvd_trans hh (Nat.gcd_dvd_left ..)
  refine ⟨u,t,n,hu,hd,?_,ht,hk,hb,Nat.dvd_trans hh (Nat.gcd_dvd_right ..),?_⟩
  · intro j hj hh' hu'
    have h₁ : cofaceFree p z j∣v := Nat.dvd_mul_right_of_dvd
      (Finset.dvd_lcm (f:=cofaceFree p z) (Finset.mem_erase.mpr ⟨hh',hj⟩)) _
    have h₂ : a (p*u)∣y := by
      rw [show y=a z*v from rfl,Nat.mul_comm (a z)]
      exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hu'))
        ((residual_spec (positive (Nat.mul_pos hp' ((prime_rows_iff hz).mp (hl hj)).1.1))).mp h₁)
    have h₃ : residual (a (p*u)) y∣1 :=
      (residual_spec (positive (Nat.mul_pos hp' hu))).mpr (by rw [Nat.one_mul];exact h₂)
    exact Nat.ne_of_gt (Nat.one_lt_pow hk.ne' ht.large) (Nat.eq_one_of_dvd_one (Nat.dvd_trans hy h₃))
  rw [he]
  exact Nat.dvd_trans hy (corner_restrict (positive (Nat.mul_pos hp' hu))
    (positive (Nat.mul_pos hp' hi'.1)) (divides (Nat.mul_dvd_mul_left _ hd)) (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.origin_tag_source
