import A211384Track22InterpExtraThirdFold

/-!
# Converting the threefold interpolation to a bound for a binary peak
-/
namespace A211384Rounding

variable {s q t x y k n b : Nat}

theorem Prior.interp_extra_third_bound (h : Prior n) (hx : 1<x) (hs : IsPrime s)
    (hl : s=19 ∨ s=29 ∨ s=37 ∨ 47≤s)
    (hn : 2*(3*(s*x))<n) (hb : H 3 s x^3≤b^2*G 3 s x^3) :
    a (3*(s*x))^2 ≤ a (3*(s*x)-1)^2*Q 2 (3*(s*x))*b^2 := by
  have hv := h.interp_extra_third_all hx hs hl hn
  have h₁ := interp_extra_balance (by decide : 1<3) hs.large hx
  have h₂ := Nat.mul_le_mul_right ((Q 3 x*a (s*x))^3) hb
  rw [←Nat.mul_pow,←h₁,Nat.mul_pow,Nat.mul_comm (b^2),Nat.mul_assoc (G .. ^3)] at h₂
  have hg : 0<G 3 s x := Nat.gcd_pos_of_pos_left _ (q_pos (by decide) (by omega))
  have h₃ := Nat.le_of_mul_le_mul_left h₂ (Nat.pow_pos hg)
  have h₄ := Nat.le_trans h₃ (Nat.mul_le_mul_left _ hv)
  have h₅ := hs.large
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by decide : 0<3)
    (Nat.mul_pos (by omega : 0<s) (by omega : 0<x))))
  rw [←Nat.pow_succ]
  rw [←quot 2 (3*(s*x))] at h₄
  exact Nat.le_trans h₄ (Nat.le_of_eq (by ac_rfl))

theorem Peak.interp_extra_third_price (h : Peak 2 q (3*(s*(t*x))))
    (hs : IsPrime s) (ht : IsPrime t) (hx : 0<x)
    (hl : s=19 ∨ s=29 ∨ s=37 ∨ 47≤s) (hc : ThreePrimesOnly 3 s t x)
    (ha : (test 2 q (3*(s*(t*x)))).oneSided (a (3*(s*(t*x))-1)+2))
    (hf : (test 2 q (3*(s*(t*x)))).fits (a (3*(s*(t*x))-1)+2))
    (hk : 0<k) (hb : H 3 s x^3≤b^2*G 3 s (t*x)^3)
    (hu : 4*k^4*b^6≤Q 2 (3*(s*(t*x)))) (hv : 4*(k*b^2)+4≤3*(s*(t*x))) :
    k*a (3*(s*(t*x))) ≤ Q 2 (q*(3*(s*(t*x))))*a (3*(s*(t*x))-1) := by
  have ht' := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have hz := Nat.mul_le_mul (by omega : 19≤s) ht'
  have he := (h.step_resets (by omega) (by omega) ha hf).1
  have hd := Nat.le_of_dvd (interp_extra_h_pos (by decide : 1<3) hs.large hx)
    (interp_extra_single_dvd threePrime hs ht hx hc he)
  have hb' := Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le (Nat.pow_pos (interp_extra_h_pos (by decide : 1<3) hs.large hx)) hb)
  have hn := lt_index h.pair.right.large (by omega : 0<2*(3*(s*(t*x))))
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hn
  exact h.interp_extra_window (by omega) hk (Nat.pos_of_mul_pos_right (by rwa [←Nat.pow_two] : 0<b*b))
    ha hf (h.before.interp_extra_third_bound ht' hs hl hn
      (Nat.le_trans (Nat.pow_le_pow_left hd _) hb)) hu hv

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_extra_third_bound
#print axioms A211384Rounding.Peak.interp_extra_third_price
