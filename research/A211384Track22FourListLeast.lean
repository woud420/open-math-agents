import A211384Track22FourListThird

/-!
# Four large primes cannot support the modulus, even with repetitions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}
set_option exponentiation.threshold 3000

theorem AboveTwo.four_list_least (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r s x, OddBand n b (p*(q*(r*(s*x)))) →
      IsPrime p → IsPrime q → IsPrime r → IsPrime s → p<q → q<r → r<s →
      FourSupport p q r s x → a (p*(q*(r*(s*x))))≤c*modulus (p*(q*(r*(s*x)))) → p<w := by
  obtain ⟨u,hu⟩ := hg.fo_rules (b+c)
  obtain ⟨v,hv⟩ := hg.triples.high ((b+c)^2500)
  obtain ⟨w,hw⟩ := hg.four_back (b+c)
  obtain ⟨l,hl⟩ := hg.five_large (b+c)
  let t := u+v+w+l+12
  refine ⟨max t (2^608028),?_⟩
  intro n p q r s x h hp hq hr hs hi hj hk hh hm
  apply Nat.lt_of_not_ge
  intro ha
  obtain ⟨ht,hb⟩ := Nat.max_le.mp ha
  have ht' : u+v+w+l+12≤p := ht
  have h₀ : OddBand n (b+c) (p*(q*(r*(s*x)))) :=
    ⟨h.before,⟨h.low.1,h.low.2.1,Nat.le_trans h.low.2.2 (by omega)⟩,h.odd⟩
  have he := four_extra h₀ hp hq hr hs hi hj hk ht hh (fun m hf hd =>
    (hl _ _ m h₀ (fun i hv => ⟨(hf i hv).1,Nat.le_trans
      (by unfold t;omega) (hf i hv).2⟩) hd).1)
  have h₁ : 0<x ∧ ¬3∣x := by
    rcases he with rfl|⟨hx,hx'⟩
    · decide
    have := hx.large
    exact ⟨by omega,fun hd => by unfold t at hx';rcases hx.factors _ hd with he|he <;> omega⟩
  have h₂ := Nat.le_mul_of_pos_right q (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) h₁.1))
  have h₃ := Nat.le_mul_of_pos_left (q*(r*(s*x))) (by omega : 0<p)
  have hn := h.low.2.1
  have h₄ := hu _ _ h₀
  have hp' : Factor (p*(q*(r*(s*x)))) p := ⟨hp,Nat.dvd_mul_right ..⟩
  have hq' : Factor (p*(q*(r*(s*x)))) q := ⟨hq,⟨p*(r*(s*x)),by ac_rfl⟩⟩
  have hr' : Factor (p*(q*(r*(s*x)))) r := ⟨hr,⟨p*(q*(s*x)),by ac_rfl⟩⟩
  have hs' : Factor (p*(q*(r*(s*x)))) s := ⟨hs,⟨p*(q*(r*x)),by ac_rfl⟩⟩
  have hf (m : List Nat) (h₅ : PrimesOver m t) :=
    hw _ _ m h₀ (fun i hv => ⟨(h₅ i hv).1,Nat.le_trans (by unfold t;omega) (h₅ i hv).2⟩)
  have ht₀ : 12≤t := by unfold t;omega
  obtain ⟨h₅,h₆⟩ := four_over_third h₀ hp hq hr ht (by omega) (by omega) he
    ⟨s,by ac_rfl⟩ hf ht₀
  obtain ⟨h₇,h₈⟩ := four_over_third h₀ hp hr hs ht (by omega) (by omega) he
    ⟨q,by ac_rfl⟩ hf ht₀
  have h₉ := (four_over_third h₀ hp hq hs ht (by omega) (by omega) he
    ⟨r,by ac_rfl⟩ hf ht₀).1
  have h₁₀ := (h₀.part (Nat.dvd_mul_left ..) (by omega : 1<q*(r*(s*x)))).2.2
  have hc := h₄.scaled_centers hp' hq' hr' hs' (by omega) hi hj hk h₁.1 h₁.2 h₅ h₉ h₇ h₁₀
    (by omega) h₆ h₈
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<q*(r*(s*x)))
  have h₁₁ := four_list_upper hp hq hr hs h₁.1 hh hi hj hk
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega : c≤b+c)))
  have := Nat.le_mul_of_pos_right q (Nat.mul_pos (by omega : 0<r) h₁.1)
  have := Nat.le_mul_of_pos_right q (Nat.mul_pos (by omega : 0<s) h₁.1)
  have := Nat.le_mul_of_pos_right r (Nat.mul_pos (by omega : 0<s) h₁.1)
  exact Nat.not_le_of_lt (hv _ _ (by omega) hd) (hc.three_max h.before hd (by omega)
    (by omega) (by omega) (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) hb hn h₁₁)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.four_list_least
