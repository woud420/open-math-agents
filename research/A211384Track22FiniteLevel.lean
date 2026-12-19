import A211384Track22LevelSplit
import A211384Track22FiniteColor

/-!
# Descent from the divisibility test and a strict improvement at odd bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.level_earlier (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hb : 0<b) (hb' : PrevCharge p q z b)
    (hl : b≤multiplier (p*q*z)) : FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hq := h.pair.right.large
  have hh : ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z)) := by
    intro he
    have := h.level_price hb hb'
    rw [show multiplier (q*z)=1 by rw [multiplier,he.2,Nat.div_self (modulus_pos _)],
      Nat.mul_one] at this
    omega
  have hf := ((h.crossing (by omega)).ridge_base hs hh).1 1 (by decide)
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

theorem Peak.level_earlier_or_factor (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (ho : p≠2 ∨ ¬2∣z) (hs : (test p q z).oneSided (a (z-1)+2)) :
    (FailedComposite p q z ∧ Earlier (p*q*z)) ∨
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧
      Q p x≤Q p (q*x) ∧ Q p (q*x)<Q p z ∧ ¬Q p z∣multiplier (p*q*z)*Q p (q*x) := by
  by_cases hh : a (q*z)=modulus (q*z)
  · exact .inr (h.level_reset_strict (fun hi=>hc (prime_iff.mp hi)) ho hh)
  have hf := ((h.crossing (by omega)).ridge_base hs (fun he=>hh he.2)).1 1 (by decide)
  exact .inl ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

theorem finite_lower_binary (b t : Nat) :
    ∃ w v, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → w≤q →
      ∃ u c y p, u≤w ∧ OddFloor (2*q*z) (b-1) t u c y ∧ Factor y p ∧ u+b+t<p ∧
        Q 2 p=c ∧ Q 2 (p-1)=c ∧ a (2*p)=a (2*p-2)+c ∧ 3∣c ∧ TwoOccurrences v y := by
  obtain ⟨s,v,hs⟩ := finite_two_occurrences b b
  rcases above_or_bounded with hg|⟨w,hw⟩
  · obtain ⟨w,hw⟩ := hg.odd_floor (b-1) (s+t+1)
    refine ⟨w,v,?_⟩
    intro q z h ho hb hq
    obtain ⟨x,hx,hi,hl,_⟩ := h.level_prior (.inr ho)
    obtain ⟨u,c,y,hu,hy,p,hp,hh⟩ := hw _ x h.before (by omega) (by rw [Nat.mul_assoc];omega)
      (by omega)
    have ht := hy.threshold
    have hv := hy.upper
    have he := hy.low
    have hi' := hy.beyond
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hy.prime_interval hp (by omega) (by omega)
    exact ⟨u,c,y,p,hu,{hy with threshold := by omega},hp,by omega,h₁,h₂,h₃,h₄,
      hs (2*q*z) y ⟨h.before,⟨by omega,hy.early,by omega⟩,hy.odd⟩ (by omega)
        hy.residue (Nat.le_trans hy.cost (Nat.mul_le_mul_right _ (by omega)))⟩
  refine ⟨w+1,v,?_⟩
  intro q z h _ _ hq
  have := hw _ h.before
  have := Nat.le_mul_of_pos_right q (by have := h.base;omega : 0<z)
  rw [Nat.mul_assoc] at *
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.level_earlier
#print axioms A211384Rounding.Peak.level_earlier_or_factor
#print axioms A211384Rounding.finite_lower_binary
