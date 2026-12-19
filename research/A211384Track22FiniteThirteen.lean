import A211384Track22FourBoundMixedTotal
import A211384Track22FiniteFloor

/-!
# The residue-one case for every multiple of thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_thirteen (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 13∣y → y%3=1 → c*modulus y<a y := by
  rcases above_or_bounded with hg|⟨w,hw⟩
  · exact hg.mixed_thirteen b c
  refine ⟨w,?_⟩
  intro n y h hy
  have := hw _ h.before
  have := h.low.2.1
  omega

theorem finite_thirteen_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → 13∣z → z%3=1 →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_thirteen b 1
  refine ⟨u,?_⟩
  intro q z h ho hb ht hd hr hs
  have hz := h.base
  have hq := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
  have hh := hu _ _ hy ht hd hr
  rw [Nat.one_mul] at hh
  have hx := h.crossing (by omega)
  apply hx.one_side hs
  intro he
  have := (hx.triple_reset hs (hx.reset he.1 he.2 proposal_pos)).2.1
  omega

theorem finite_thirteen_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → 13∣z → z%3=1 →
      share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_thirteen_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hz hd hr hs
  obtain ⟨hf,_⟩ := ht q z h ho hb (by omega) hd hr hs
  have hc : ¬Nat.Prime z := fun he => by
    rcases (Nat.dvd_prime he).mp hd with h|h <;> omega
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))

theorem finite_floor_rough (b t : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ u c y p, u≤w ∧ OddFloor (2*q*z) b t u c y ∧ AllOver 17 y ∧
        Factor y p ∧ u+b+t<p ∧ Q 2 p=c ∧ Q 2 (p-1)=c ∧ a (2*p)=a (2*p-2)+c ∧ 3∣c := by
  obtain ⟨i,hi⟩ := finite_thirteen b b
  obtain ⟨w,hw⟩ := finite_floor_binary b (t+i)
  refine ⟨w,?_⟩
  intro q z h hl hn
  obtain ⟨u,c,y,p,hu,hy,hp,hh,he⟩ := hw _ _ h hl hn
  have := hy.threshold
  have := hy.beyond
  have ho : OddFloor (2*q*z) b t u c y := { hy with threshold := by omega }
  refine ⟨u,c,y,p,hu,ho,?_,hp,by omega,he⟩
  intro d hd
  have h₁ : ¬13∣y := fun hv => Nat.not_lt_of_ge
    (Nat.le_trans hy.cost (Nat.mul_le_mul_right _ hy.upper))
    (hi _ _ ⟨h.before,⟨by omega,hy.early,by have := hy.low;have := hy.upper;omega⟩,hy.odd⟩
      (by omega) hv hy.residue)
  have h₂ : ∀ j, j≤16 → 1<j → 2∣j ∨ 3∣j ∨ 5∣j ∨ 7∣j ∨ 11∣j ∨ 13∣j := by
    intro j hj
    interval_cases j <;> decide
  have hs := hy.small
  have ht := hy.odd
  apply Nat.lt_of_not_ge
  intro he
  rcases h₂ d he hd.prime.large with hh|hh|hh|hh|hh|hh <;>
    have := Nat.dvd_trans hh hd.dvd <;> omega

end A211384Rounding
#print axioms A211384Rounding.finite_thirteen
#print axioms A211384Rounding.finite_thirteen_failure
#print axioms A211384Rounding.finite_thirteen_descent
#print axioms A211384Rounding.finite_floor_rough
