import A211384Track22OffsetLEvenPeak
import A211384Track22FiniteGrowth

/-!
# Unconditional reduction to large odd exact resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Uniform, nonvacuous control before each prefix. The witness lies no
further to the right than the supplied low index. -/
theorem finite_low_odd (hc : 2≤c) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, y≤x ∧ OffsetOddWitness n (c^6*b) c t y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_rich_odd hc b t
  refine ⟨u+1,?_⟩
  intro n x h hx hn
  have := hu n h
  omega

theorem finite_binary_odd (hc : 2≤c) (b t : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ y, OffsetOddWitness (2*q*z) (c^6*b) c t y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_binary_odd hc b t
  refine ⟨u+1,?_⟩
  intro q z h _ hx
  have := hu _ h.before
  rw [Nat.mul_assoc] at this
  omega

theorem finite_peak_odd (hc : 2≤c) (k t : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → z≤k → w≤p*q*z →
      p=2 ∧ ∃ y, OffsetOddWitness (p*q*z) (c^6*a (2*k)) c t y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_peak_odd hc k t
  refine ⟨u+1,?_⟩
  intro p q z h _ _ hx
  have := hu _ h.before
  omega

theorem finite_odd_descent (hc : 2≤c) (k t : Nat) :
    ∃ w, ∀ n, ¬Prior n →
      ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n ∧
        (p*q*z<w ∨ k<z ∨ (p=2 ∧ ∃ y, OffsetOddWitness (p*q*z) (c^6*a (2*k)) c t y)) := by
  obtain ⟨w,hw⟩ := finite_peak_odd hc k t
  refine ⟨w,?_⟩
  intro n h
  obtain ⟨p,q,z,hp,hi⟩ := peak_exists h
  have hh : ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n := by
    rcases Nat.le_total p q with hl|hl
    · exact ⟨p,q,z,hp,hl,hi⟩
    exact ⟨q,p,z,hp.symm,hl,by rw [Nat.mul_comm q];exact hi⟩
  obtain ⟨u,v,x,hu,hv,hx⟩ := hh
  refine ⟨u,v,x,hu,hv,hx,?_⟩
  by_cases he : u*v*x<w
  · exact .inl he
  by_cases he' : k<x
  · exact .inr (.inl he')
  exact .inr (.inr (hw u v x hu hv (by omega) (by omega)))

theorem finite_low_iff_odd (hc : 2≤c) :
    (∀ b, ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w) ↔
    (∀ b, ∃ t, OffsetOddStop b c t) := by
  constructor
  · intro hh b
    obtain ⟨w,hw⟩ := hh b
    exact ⟨w,fun n x h hx hn _ hl _ _ => Nat.not_lt_of_ge hx (hw n x h hn hl)⟩
  intro hh b
  obtain ⟨t,ht⟩ := hh (c^6*b)
  obtain ⟨w,hw⟩ := finite_low_odd hc b t
  refine ⟨w,?_⟩
  intro n x h hn hl
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨y,_,hy⟩ := hw n x h hx hn hl
  exact ht n y h hy.large hy.early hy.odd hy.low hy.exactReset hy.jump

end A211384Rounding
#print axioms A211384Rounding.finite_low_odd
#print axioms A211384Rounding.finite_binary_odd
#print axioms A211384Rounding.finite_peak_odd
#print axioms A211384Rounding.finite_odd_descent
#print axioms A211384Rounding.finite_low_iff_odd
