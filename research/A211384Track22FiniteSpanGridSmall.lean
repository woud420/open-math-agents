import A211384Track22FiniteSpanGridLog

/-!
# Small-divisor and small-prime estimates for the binary side
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

def spanSmall (z B : Nat) : Finset Nat :=
  (Finset.range (B^2+1)).filter (fun i=>1< i ∧ ¬2∣i ∧ i∣z)

theorem Peak.span_grid_odd (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (hb : 2≤B) :
    (spanSmall z B).card≤21*(Nat.log 2 z+1) := by
  have h₁ : SpanFall q z := ⟨h,hz,hd⟩
  have h₂ := (h.high_slot (by omega) hs hf hh).2.1
  have h₃ := (h.step_resets (by omega) (by omega) hs hf).2.1
  have h₄ : ∀ i∈spanSmall z B, SpanOddDiv z i ∧ i≤B^2 := by
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    exact ⟨hp,Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩
  by_cases hh' : B≤z
  · exact h₁.log h₂ h₃ hq h₄ hb hh'
  have h₅ : 24*z^4≤q := Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _)) hq
  refine h₁.log h₂ h₃ h₅ ?_ (by omega) (Nat.le_refl _)
  intro i hi
  have hr := (h₄ _ hi).1
  exact ⟨hr,Nat.le_trans (Nat.le_of_dvd (by omega) hr.2.2)
    (Nat.le_self_pow (by decide) _)⟩

theorem Peak.span_grid_choose (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (hb : 2≤B)
    (he : ∀ p∈e, Factor z p ∧ 2<p ∧ p≤t) (hk : 0<k) (hv : t^k≤B^2) :
    e.card.choose k≤21*(Nat.log 2 z+1) := by
  obtain ⟨f,hc,hp⟩ := A211384Rounding.span_grid_choose (e:=e)
    (fun p hp=>⟨(he _ hp).1,(he _ hp).2.1⟩)
    (fun p hp=>⟨by have := he p hp;omega,by rw [Nat.mul_one];exact (he _ hp).2.2⟩ :
      ∀ p∈e,1≤p ∧ p≤t*1) hk
  rw [←hc]
  refine Nat.le_trans (Finset.card_le_card ?_) (h.span_grid_odd hz hs hf hh hd hq hb)
  intro r hr
  obtain ⟨ho,_,hu⟩ := hp r hr
  rw [Nat.one_pow,Nat.mul_one] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ho⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_odd
#print axioms A211384Rounding.Peak.span_grid_choose
