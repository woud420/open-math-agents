import A211384Track22InterpExtraGeneral

/-!
# A pointwise endpoint bound at all eligible pairs
-/
namespace A211384Rounding

variable {r s q t x y k n b : Nat}

theorem Prior.interp_extra_general_bound (h : Prior n) (hx : 1<x) (hr : IsPrime r)
    (hs : IsPrime s) (hg : 5≤r) (hl : r<s) (hh : r=5 → s≠7 ∧ s≠13)
    (hn : 2*(r*(s*x))<n) (hb : H r s x≤b*G r s x) :
    a (r*(s*x))^2 ≤ a (r*(s*x)-1)^2*Q 2 (r*(s*x))*b^2 := by
  have hv := h.interp_extra_general hx hr hs hg hl hh (by omega)
  have ho := odd_prime_not_even hr (by omega)
  have ho' := odd_prime_not_even hs (by omega)
  have hu : Q 2 x≤Q 2 (r*(s*x)) := by
    rw [←Nat.mul_assoc]
    exact h.row (by decide) (Nat.mul_pos (by omega) (by omega)) hx
      (.inr (fun hd=>ho' ((twoPrime.coprime_of_not_dvd ho).dvd_of_dvd_mul_left hd)))
      (by rwa [Nat.mul_assoc])
  have h₀ : 0<G r s x := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have h₁ := interp_extra_balance hr.large hs.large hx
  have h₂ := Nat.mul_le_mul_right (Q r x*a (s*x)) hb
  rw [←h₁,Nat.mul_comm b,Nat.mul_assoc (G ..) b] at h₂
  have h₃ := Nat.pow_le_pow_left (Nat.le_of_mul_le_mul_left h₂ h₀) 2
  rw [Nat.mul_comm b,Nat.mul_pow] at h₃
  exact Nat.le_trans h₃ (Nat.mul_le_mul_right _ (Nat.le_trans hv (Nat.mul_le_mul_left _ hu)))

theorem Peak.interp_extra_general_price (h : Peak 2 q (r*(s*(t*x))))
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hx : 0<x)
    (hg : 5≤r) (hl : r<s) (hh : r=5 → s≠7 ∧ s≠13) (hc : ThreePrimesOnly r s t x)
    (ha : (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2))
    (hf : (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2))
    (hk : 0<k) (hb : H r s x≤b*G r s (t*x))
    (hu : 4*k^4*b^6≤Q 2 (r*(s*(t*x)))) (hv : 4*(k*b^2)+4≤r*(s*(t*x))) :
    k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  have ht' := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have hz := Nat.mul_le_mul hg (Nat.mul_le_mul (by omega : 6≤s) ht')
  have he := (h.step_resets (by omega) (by omega) ha hf).1
  have hd := Nat.le_of_dvd (interp_extra_h_pos hr.large hs.large hx)
    (interp_extra_single_dvd hr hs ht hx hc he)
  have hb' := Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le (interp_extra_h_pos hr.large hs.large hx) hb)
  have hn := lt_index h.pair.right.large (by omega : 0<2*(r*(s*(t*x))))
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hn
  exact h.interp_extra_window (by omega) hk hb' ha hf
    (h.before.interp_extra_general_bound ht' hr hs hg hl hh hn (Nat.le_trans hd hb)) hu hv

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_extra_general_bound
#print axioms A211384Rounding.Peak.interp_extra_general_price
