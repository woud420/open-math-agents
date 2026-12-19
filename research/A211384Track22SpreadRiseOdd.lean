import A211384Track22SpreadRiseEven

/-!
# The cost of a prime divisor with residue two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.rise_semiprime (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, NoOneRise n (C*b) t C → Prior n → w≤x → 2*x<n → ¬2∣x →
      Q 2 x≤b → ¬ThreeDistinct x → x%3≠2 := by
  obtain ⟨u,hu⟩ := hg.low_previous b
  obtain ⟨v,hv⟩ := hg.rise_even_two b t C hC
  refine ⟨u+v+1,?_⟩
  intro n x hs h hx hn ho hc hh he
  have hf := hu _ _ h (by omega) hn hc hh
  exact hv _ _ hs h (by omega) (by omega) (by omega) (by omega) hf

theorem AboveTwo.rise_prime_rule (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, NoOneRise n (C*b) t C → OddBand n b x → w≤x →
      ∀ p, Factor x p → p%3≠2 := by
  obtain ⟨u,hu⟩ := hg.rise_semiprime b t C hC
  obtain ⟨v,hv⟩ := hg.triples.large_factor b (u+4)
  refine ⟨v,?_⟩
  intro n x hs h hx p hp
  obtain ⟨q,hq,hd,hh⟩ := hv n x h.before hx h.low.2.1 h.odd h.low.2.2
  have hp' := hp.prime.large
  have hq' := hq.large
  have ho : ¬2∣q := fun he => h.odd (Nat.dvd_trans he hd)
  have ho' : ¬2∣p := fun he => h.odd (Nat.dvd_trans he hp.dvd)
  by_cases he : u≤p
  · have hh := h.part hp.dvd hp'
    exact hu _ _ hs h.before he hh.2.1 ho' hh.2.2 (no_three_prime hp.prime)
  have hh' := h.part hd hq'
  have h₂ := hu _ _ hs h.before (by omega) hh'.2.1 ho hh'.2.2 (no_three_prime hq)
  have h₃ : ¬3∣q := by
    intro he
    have := hq.factors 3 he
    omega
  have hi : q%3=1 := by omega
  have hv := h.pair hp ⟨hq,hd⟩ (by omega)
  have h₄ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have ho'' : ¬2∣p*q := fun h₂ => ho ((twoPrime.coprime_of_not_dvd ho').dvd_of_dvd_mul_left h₂)
  have h₅ := hu _ _ hs h.before (by omega) hv.2.1 ho'' hv.2.2 (no_three_pair hp.prime hq)
  intro hf
  exact h₅ (by rw [Nat.mul_mod,hf,hi])

theorem AboveTwo.rise_odd_rule (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, NoOneRise n (C*b) t C → OddBand n b x → w≤x → x%3≠2 := by
  obtain ⟨w,hw⟩ := hg.rise_prime_rule b t C hC
  exact ⟨w,fun n x hs h hx => many_product (by have := h.low.1;omega) (hw n x hs h hx)⟩


end A211384Rounding
#print axioms A211384Rounding.AboveTwo.rise_semiprime
#print axioms A211384Rounding.AboveTwo.rise_prime_rule
#print axioms A211384Rounding.AboveTwo.rise_odd_rule
