import A211384Track22FiniteGreedyOriginWideBundleScale

/-!
# Cubic interpolation at the intersection with the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_bundle_cube (h : Prior n) (hu : 0<u) (ho : ¬2∣u) (hx : 1<x)
    (ha : i≤u^2*x) (hb : u^3*x≤r) (hn : r<n) :
    a i^3≤a r^2*a x := by
  have h₁ : u*(u*x)=u^2*x := by ring
  have h₂ : u*(u^2*x)=u^3*x := by ring
  have h₃ : u^2*x≤r := le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu (by decide : 2≤3))) hb
  have h₄ := h.product hu hu hx (.inl ho) (lt_of_eq_of_lt h₁ (lt_of_le_of_lt h₃ hn))
  rw [h₁,←sq] at h₄
  have h₅ : 1<u*x := lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ hu)
  have h₆ := h.origin_short_product hu hu h₅ (.inl ho)
    (lt_of_le_of_lt (show u*(u*(u*x))≤r by rw [h₁,h₂];exact hb) hn)
    h₁.ge h₁.ge (show u*(u*(u*x))≤r by rw [h₁,h₂];exact hb) le_rfl
  have h₇ := Nat.pow_le_pow_left h₆ 2
  rw [Nat.mul_pow (a r)] at h₇
  apply le_trans (Nat.pow_le_pow_left (term_mono ha) _)
  apply Nat.le_of_mul_le_mul_left _ (positive (by positivity : 0<u^2*x))
  exact le_trans (le_of_eq (by ring)) (le_trans h₇
    (le_trans (Nat.mul_le_mul_left _ h₄) (le_of_eq (by ring))))

theorem Peak.origin_bundle_small (h : Peak p p z) (hp : 3375≤p) (hz : p<z)
    (hr : r∣z) (hl : 3*r≤p) (hh : p/3<r^2) :
    a (Nat.gcd (p*p*z/r) (p*z))^3≤a (p*z)^2*a (z-1) := by
  obtain ⟨u,hu,ho,h₁,h₂⟩ := origin_bundle_scale hp
  have hv := origin_bundle_one (by omega : 3≤p) hh
  have h₃ : p*(z/r)≤u^2*(z-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    rw [Nat.mul_left_comm,Nat.mul_div_cancel' hr,←Nat.mul_assoc r,Nat.mul_comm r]
    apply le_trans _ (Nat.mul_le_mul_right _ (origin_bundle_scaled hh h₂))
    rw [Nat.succ_mul]
    conv_lhs => rw [show z=(z-1)+1 by omega,Nat.mul_succ]
    omega
  have h₄ : u^3*(z-1)≤p*z := Nat.mul_le_mul h₁ (Nat.sub_le ..)
  have h₅ : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    exact lt_mul_of_one_lt_left (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [origin_outer_index h.pair.left (by omega) hr (by omega)]
  exact h.before.origin_bundle_cube (by omega) ho (by omega : 1<z-1) h₃ h₄ h₅

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_bundle_cube
#print axioms A211384Rounding.Peak.origin_bundle_small
