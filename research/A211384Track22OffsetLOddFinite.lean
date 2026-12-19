import A211384Track22OffsetLEvenFinite

/-!
# The uniform bound is equivalent to bounded jumps at each fixed odd-index quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- The required relative jump can depend arbitrarily on the low
quotient bound of the resulting odd index. -/
theorem finite_odd_variable (f : Nat → Nat) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y d, t≤y ∧ y≤x ∧ ¬2∣y ∧ Q 2 y≤d ∧ d≤oddPrice f b 6 ∧
        a y=modulus y ∧ f d*a (y-1)<a y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_variable_odd f b t
  refine ⟨u+1,?_⟩
  intro n x h hx hn
  have := hu n h
  omega

theorem offset_finite_max (g : Nat → Nat) (B : Nat) :
    ∃ t, ∀ d, d≤B → g d≤t := by
  induction B with
  | zero => exact ⟨g 0,fun d hd => by rw [show d=0 by omega]⟩
  | succ B ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+g (B+1),?_⟩
    intro d hd
    by_cases hh : d=B+1
    · rw [hh];omega
    have := hu d (by omega)
    omega

/-- A bound for the jump at every fixed low odd quotient suffices.
The bound can be arbitrary as a function of that quotient. -/
theorem finite_low_iff_jump :
    (∀ b, ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w) ↔
    (∀ b, ∃ c t, OffsetOddStop b c t) := by
  constructor
  · intro hh b
    obtain ⟨w,hw⟩ := hh b
    exact ⟨2,w,fun n x h hx hn _ hl _ _ => Nat.not_lt_of_ge hx (hw n x h hn hl)⟩
  intro hh b
  let f := fun i => Classical.choose (hh i)
  let g := fun i => Classical.choose (Classical.choose_spec (hh i))
  have he : ∀ i, OffsetOddStop i (f i) (g i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hh i))
  obtain ⟨t,ht⟩ := offset_finite_max g (oddPrice f b 6)
  obtain ⟨w,hw⟩ := finite_odd_variable f b t
  refine ⟨w,?_⟩
  intro n x h hn hl
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨y,d,hy,hi,ho,hq,hd,hm,hr⟩ := hw n x h hx hn hl
  exact he d n y h (Nat.le_trans (ht d hd) hy) (by omega) ho hq hm hr

theorem finite_binary_from_jump (hs : ∀ b, ∃ c t, OffsetOddStop b c t) (b : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → q*z<w := by
  obtain ⟨t,ht⟩ := finite_low_iff_jump.mpr hs b
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b t
    refine ⟨w,?_⟩
    intro q z h hb
    apply Nat.lt_of_not_ge
    intro hx
    obtain ⟨y,hy,hi,hq⟩ := hw q z h hb hx
    exact Nat.not_lt_of_ge hy (ht _ _ h.before (by rw [Nat.mul_assoc];omega) hq)
  refine ⟨u+1,?_⟩
  intro q z h _
  have := hu _ h.before
  rw [Nat.mul_assoc] at this
  omega

theorem finite_base_from_jump (hs : ∀ b, ∃ c t, OffsetOddStop b c t) (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → p*q*z<w := by
  obtain ⟨u,hu⟩ := finite_binary_from_jump hs (a (2*k))
  obtain ⟨v,hv⟩ := finite_peak_odd (by decide : 2≤2) k 1
  have he (p q z : Nat) (h : Peak p q z) (hl : p≤q) (hz : z≤k) :
      p*q*z<v+2*u := by
    by_cases hi : p*q*z<v
    · omega
    obtain ⟨rfl,_⟩ := hv p q z h hl hz (by omega)
    have := hu q z h (bounded_transfer (by have := h.base;omega) hz)
    rw [Nat.mul_assoc]
    omega
  refine ⟨v+2*u,?_⟩
  intro p q z h hz
  rcases Nat.le_total p q with hl|hl
  · exact he p q z h hl hz
  rw [Nat.mul_comm p q]
  exact he q p z h.symm hl hz

end A211384Rounding
#print axioms A211384Rounding.finite_odd_variable
#print axioms A211384Rounding.offset_finite_max
#print axioms A211384Rounding.finite_low_iff_jump
#print axioms A211384Rounding.finite_binary_from_jump
#print axioms A211384Rounding.finite_base_from_jump
