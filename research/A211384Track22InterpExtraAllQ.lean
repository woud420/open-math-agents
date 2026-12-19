import A211384Track22InterpExtraDvd

/-!
# Simultaneous uniform improvement for every q and t
-/
namespace A211384Rounding

variable {q r s t x z k b : Nat}

def ExtraPeakGrowth :=
  ∀ b, ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → q*z<w

theorem interp_extra_all_q (hh : ExtraPeakGrowth) (k b : Nat) :
    ∃ w, ∀ q r s t x, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 100≤r → r<s → ThreePrimesOnly r s t x →
      (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2) →
      (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2) →
      H r s x≤b → w≤q*(r*(s*(t*x))) →
      k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := hh (k^3*b^6)
  refine ⟨w,?_⟩
  intro q r s t x h hr hs ht hx hg hl hc ha hf hb hn
  apply h.interp_extra_triple_one_sided hr hs ht hx hg hl hc ha hf
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  exact Nat.le_of_not_lt fun he=> Nat.not_lt_of_ge hn (hw _ _ h (Nat.le_of_lt he))

theorem interp_extra_fixed_pair (hh : ExtraPeakGrowth) (r s x k : Nat) :
    ∃ w, ∀ q t, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 100≤r → r<s → ThreePrimesOnly r s t x →
      (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2) →
      (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2) →
      w≤q*(r*(s*(t*x))) →
      k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := interp_extra_all_q hh k (H r s x)
  exact ⟨w,fun q t h hr hs ht hx hg hl hc ha hf hn=>
    hw q r s t x h hr hs ht hx hg hl hc ha hf (Nat.le_refl _) hn⟩

end A211384Rounding
#print axioms A211384Rounding.interp_extra_all_q
#print axioms A211384Rounding.interp_extra_fixed_pair
