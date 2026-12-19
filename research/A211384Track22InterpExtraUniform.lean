import A211384Track22InterpExtraTriple

/-!
# Arbitrary endpoint improvement at a fixed pair of large prime factors
-/
namespace A211384Rounding

variable {r s q t x n k b : Nat}

def ExtraGrowth :=
  ∀ b, ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w

theorem interp_extra_uniform (hg : ExtraGrowth) (b k : Nat) :
    ∃ w, ∀ r s q t x, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 100≤r → r<s → ThreePrimesOnly r s t x →
      a (r*(s*(t*x)))=modulus (r*(s*(t*x))) →
      a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x)))) →
      InterpBill q r s x ≤ b*InterpGain q r s (t*x) → w≤t*x →
      k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := hg ((k*b)^6)
  refine ⟨w,?_⟩
  intro r s q t x h hr hs ht hx hv hl hc hz hm hb hn
  have h₀ := ht.large
  have h₁ := Nat.le_mul_of_pos_right t hx
  have h₂ := Nat.le_mul_of_pos_left (t*x) (by omega : 0<s)
  have h₃ := Nat.le_mul_of_pos_left (s*(t*x)) (by omega : 0<r)
  have h₄ := Nat.mul_le_mul_right (r*(s*(t*x))) h.pair.right.large
  have hh : (k*b)^6≤Q 2 (t*x) := Nat.le_of_not_lt fun hd=>
    Nat.not_lt_of_ge hn (hw _ _ h.before (by rw [Nat.mul_assoc 2 q];omega) (Nat.le_of_lt hd))
  apply h.interp_extra_triple hr hs ht hx hv hl hc hz hm
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _)
  rw [←Nat.mul_assoc,Nat.mul_pow,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hh

theorem interp_extra_unbounded (hg : ExtraGrowth) (r s q x k : Nat) :
    ∃ w, ∀ t, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 100≤r → r<s → ThreePrimesOnly r s t x →
      a (r*(s*(t*x)))=modulus (r*(s*(t*x))) →
      a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x)))) →
      w≤t → k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := interp_extra_uniform hg (InterpBill q r s x) k
  refine ⟨w,?_⟩
  intro t h hr hs ht hx hv hl hc hz hm hn
  have hq := h.pair.right.large
  have ha := ht.large
  have hb := Nat.le_mul_of_pos_right t hx
  have hh := Nat.le_mul_of_pos_left (t*x) (by omega : 0<q)
  have hi : 0<InterpGain q r s (t*x) := Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))
  exact hw r s q t x h hr hs ht hx hv hl hc hz hm (Nat.le_mul_of_pos_right _ hi) (by omega)

end A211384Rounding
#print axioms A211384Rounding.interp_extra_uniform
#print axioms A211384Rounding.interp_extra_unbounded
