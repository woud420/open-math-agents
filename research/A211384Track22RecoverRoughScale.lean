import A211384Track22RecoverStepReturn

/-!
# Transporting a doubling record to a product split
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L m : ℕ}

theorem FirstTie.rough_scale (ht : FirstTie n z x y) (h₀ : StepWindow k L h)
    (hb : 3*2^(stepCut k L h) ≤ b) (hn : 2^m*b < n) :
    2^(stepGain k L*m) * a b^(13*h+1) ≤ a (2^m*b)^(13*h+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := Nat.le_mul_of_pos_left b (Nat.two_pow_pos m)
    rw [show 2^(m+1)=2*2^m from Nat.pow_succ',Nat.mul_assoc 2] at hn ⊢
    have he := ht.smooth_lower h₀ (hb.trans hm) hn
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^stepGain k L),Nat.mul_assoc]
    refine (Nat.mul_le_mul he.le (ih (by omega))).trans ?_
    rw [←Nat.mul_pow,quot]

theorem FirstTie.rough_split (ht : FirstTie n z x y)
    (hi : i < n) (he : i = r*s) (hr : 3*d ≤ r) (hs : 3*d ≤ s) (hd : 1 < d) :
    a r*a s ≤ a (i/d)*a d := by
  have hh := (ht.previous hd (by omega : 2*d ≤ r) hs
    ((Nat.div_le_self i d).trans_lt hi) (by
      rw [←he]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (Nat.lt_succ_self _)))
  exact hh.elim (fun h => h.le) (fun h => h.2.2.2.2.ge)

theorem FirstTie.rough_price (ht : FirstTie n z x y) (h₀ : StepWindow k L h)
    (hi : i < n) (he : i = r*s) (hr : 3*2^m ≤ r) (hs : 3*2^m ≤ s) (hm : 0 < m)
    (hb : 3*2^(stepCut k L h)*2^m ≤ i)
    (hd : (c*a (2^m))^(13*h+1) ≤ 2^(stepGain k L*m)) :
    c*(a r*a s) ≤ a i := by
  have hv := ht.rough_split hi he hr hs (Nat.one_lt_two_pow hm.ne')
  have hg := Nat.mul_div_le i (2^m)
  have hh := ht.rough_scale h₀ ((Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr hb)
    (hg.trans_lt hi)
  have hu := (Nat.mul_le_mul_right _ hd).trans hh
  rw [←Nat.mul_pow] at hu
  have hw := (Nat.pow_le_pow_iff_left (by omega : 13*h+1 ≠ 0)).mp hu
  refine (Nat.mul_le_mul_left c hv).trans ?_
  rw [Nat.mul_comm (a (i/2^m)),←Nat.mul_assoc]
  exact hw.trans (term_mono hg)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.rough_scale
#print axioms A211384Rounding.LastFall.FirstTie.rough_split
#print axioms A211384Rounding.LastFall.FirstTie.rough_price
