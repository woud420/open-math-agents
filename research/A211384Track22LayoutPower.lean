import A211384Track22LayoutLimit
import A211384Track22OffsetLPeriodicAny

/-!
# Uniform bounds for the exponent of every prime in a low index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.layout_power (hg : AboveTwo) (hc : LayoutCost) (b : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b → IsPrime p → p^k∣x → k<w := by
  obtain ⟨t,ht⟩ := hg.layout_four hc b
  obtain ⟨u,hu⟩ := hg.offset_unbounded_target b t
  refine ⟨u,?_⟩
  intro n x p k h hx hn hb hp hd
  apply Nat.lt_of_not_ge
  intro hk
  obtain ⟨_,_,j,_,_,hh,l,hs,hl,he⟩ := hu n x p k h hx hn hb hp hd hk
  have := ht n _ l hh hs (by rw [hl];exact Nat.dvd_refl _)
  omega

theorem AboveTwo.layout_previous (hg : AboveTwo) (hc : LayoutCost) (b : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → Q 2 (y-1)≤Q 2 y := by
  obtain ⟨t,ht⟩ := hg.layout_limit hc b b
  refine ⟨t,?_⟩
  intro n y h hy
  have := h.low.1
  have := h.odd
  apply Nat.le_of_not_lt
  intro hh
  exact Nat.not_le_of_lt (ht n y h hy) (Nat.le_trans
    (step_small (by omega) (Nat.le_refl _) hh) (Nat.mul_le_mul_right _ h.low.2.2))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.layout_power
#print axioms A211384Rounding.AboveTwo.layout_previous
