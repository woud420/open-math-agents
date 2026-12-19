import A211384Track22LayoutPower
import A211384Track22JointFiveBound

/-!
# All large factors and bounded prime exponents at every low index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem layout_cost : LayoutCost := by
  intro n b p A B C D E d k
  exact FiveLayout.fee_bound

theorem AboveTwo.large_no_reset (hg : AboveTwo) (b c : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → c*modulus y<a y :=
  hg.layout_limit layout_cost b c

theorem AboveTwo.large_four (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x → l.length≤4 :=
  hg.layout_four layout_cost b

theorem AboveTwo.all_power (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b → IsPrime p → p^k∣x → k<w :=
  hg.layout_power layout_cost b

theorem AboveTwo.large_previous (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → Q 2 (y-1)≤Q 2 y :=
  hg.layout_previous layout_cost b

end A211384Rounding
#print axioms A211384Rounding.layout_cost
#print axioms A211384Rounding.AboveTwo.large_no_reset
#print axioms A211384Rounding.AboveTwo.large_four
#print axioms A211384Rounding.AboveTwo.all_power
#print axioms A211384Rounding.AboveTwo.large_previous
