import A211384Track22InterpExtraGeneralBound

/-!
# The uniform endpoint bound for two fixed primes greater than three
-/
namespace A211384Rounding

variable {r s q t x y k n b : Nat}

theorem interp_extra_general_uniform (hg : ExtraPeakGrowth) (k b : Nat) :
    ∃ w, ∀ r s q t x, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 5≤r → r<s → (r=5 → s≠7 ∧ s≠13) → ThreePrimesOnly r s t x →
      (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2) →
      (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2) →
      H r s x≤b*G r s (t*x) → w≤r*(s*(t*x)) →
      k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := hg (4*k^4*b^6)
  refine ⟨w+4*(k*b^2)+4,?_⟩
  intro r s q t x h hr hs ht hx hv hl hh hc ha hf hb hn
  by_cases hk : k=0
  · rw [hk,Nat.zero_mul];exact Nat.zero_le _
  have hq := h.pair.right.large
  have hm := Nat.le_mul_of_pos_left (r*(s*(t*x))) (by omega : 0<q)
  exact h.interp_extra_general_price hr hs ht hx hv hl hh hc ha hf (by omega) hb
    (Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge (by omega : w≤q*(r*(s*(t*x))))
      (hw _ _ h (Nat.le_of_lt he))) (by omega)

theorem interp_extra_general_fixed (hg : ExtraPeakGrowth) (r s x k : Nat) :
    ∃ w, ∀ q t, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 5≤r → r<s → (r=5 → s≠7 ∧ s≠13) → ThreePrimesOnly r s t x →
      (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2) →
      (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2) →
      w≤r*(s*(t*x)) →
      k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := interp_extra_general_uniform hg k (H r s x)
  refine ⟨w,?_⟩
  intro q t h hr hs ht hx hv hl hh hc ha hf hn
  have ht' := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  exact hw r s q t x h hr hs ht hx hv hl hh hc ha hf (Nat.le_mul_of_pos_right _
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))) hn

end A211384Rounding
#print axioms A211384Rounding.interp_extra_general_uniform
#print axioms A211384Rounding.interp_extra_general_fixed
