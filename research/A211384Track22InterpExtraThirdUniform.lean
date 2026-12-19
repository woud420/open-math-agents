import A211384Track22InterpExtraThirdBound

/-!
# The uniform endpoint bound for three and a second eligible prime
-/
namespace A211384Rounding

variable {s q t x y k n b : Nat}

theorem interp_extra_third_uniform (hg : ExtraPeakGrowth) (k b : Nat) :
    ∃ w, ∀ s q t x, Peak 2 q (3*(s*(t*x))) → IsPrime s → IsPrime t →
      0<x → (s=19 ∨ s=29 ∨ s=37 ∨ 47≤s) → ThreePrimesOnly 3 s t x →
      (test 2 q (3*(s*(t*x)))).oneSided (a (3*(s*(t*x))-1)+2) →
      (test 2 q (3*(s*(t*x)))).fits (a (3*(s*(t*x))-1)+2) →
      H 3 s x^3≤b^2*G 3 s (t*x)^3 → w≤3*(s*(t*x)) →
      k*a (3*(s*(t*x))) ≤ Q 2 (q*(3*(s*(t*x))))*a (3*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := hg (4*k^4*b^6)
  refine ⟨w+4*(k*b^2)+4,?_⟩
  intro s q t x h hs ht hx hl hc ha hf hb hn
  by_cases hk : k=0
  · rw [hk,Nat.zero_mul];exact Nat.zero_le _
  have hq := h.pair.right.large
  have hm := Nat.le_mul_of_pos_left (3*(s*(t*x))) (by omega : 0<q)
  exact h.interp_extra_third_price hs ht hx hl hc ha hf (by omega) hb
    (Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge (by omega : w≤q*(3*(s*(t*x))))
      (hw _ _ h (Nat.le_of_lt he))) (by omega)

theorem interp_extra_third_fixed (hg : ExtraPeakGrowth) (s x k : Nat) :
    ∃ w, ∀ q t, Peak 2 q (3*(s*(t*x))) → IsPrime s → IsPrime t →
      0<x → (s=19 ∨ s=29 ∨ s=37 ∨ 47≤s) → ThreePrimesOnly 3 s t x →
      (test 2 q (3*(s*(t*x)))).oneSided (a (3*(s*(t*x))-1)+2) →
      (test 2 q (3*(s*(t*x)))).fits (a (3*(s*(t*x))-1)+2) →
      w≤3*(s*(t*x)) →
      k*a (3*(s*(t*x))) ≤ Q 2 (q*(3*(s*(t*x))))*a (3*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := interp_extra_third_uniform hg k (H 3 s x^2)
  refine ⟨w,?_⟩
  intro q t h hs ht hx hl hc ha hf hn
  have ht' := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have hp := interp_extra_h_pos (by decide : 1<3) hs.large hx
  have hv : 0<G 3 s (t*x) := Nat.gcd_pos_of_pos_left _ (q_pos (by decide) (by omega))
  apply hw s q t x h hs ht hx hl hc ha hf _ hn
  rw [←Nat.pow_mul,show 2*2=3+1 by decide,Nat.pow_succ]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ hp)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hv))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_third_uniform
#print axioms A211384Rounding.interp_extra_third_fixed
