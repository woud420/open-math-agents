import A211384Track22OffsetLEvenStop
import A211384Track22SharedPeak

/-!
# An earlier odd exact reset at a first decrease with bounded base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- A remaining exceptional odd reset with three large prime deletions. -/
structure OffsetOddWitness (n b c t y : Nat) : Prop where
  large : t≤y
  early : 2*y<n
  odd : ¬2∣y
  three : ¬3∣y
  five : ¬5∣y
  low : Q 2 y≤b
  exactReset : a y=modulus y
  jump : c*a (y-1)<a y
  distinct : ThreeLarge y t

theorem AboveTwo.offset_rich_odd (hg : AboveTwo) (hc : 2≤c) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, y≤x ∧ OffsetOddWitness n (c^6*b) c t y := by
  obtain ⟨u,hu⟩ := hg.odd_small (c^6*b) 1
  obtain ⟨v,hv⟩ := hg.three_large (c^6*b) t
  obtain ⟨w,hw⟩ := hg.offset_large_odd hc b (t+u+v+3)
  refine ⟨w,?_⟩
  intro n x h hx hn hl
  obtain ⟨y,hy,hi,ho,hq,hr,hh⟩ := hw n x h hx hn hl
  have hh' : ¬(3∣y ∨ 5∣y) := by
    intro he
    have := hu n y h (by omega) (by omega) ho he hq
    rw [Nat.one_mul] at this
    omega
  have hp := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<y)) hq
  exact ⟨y,hi,by omega,by omega,ho,(fun hh => hh' (.inl hh)),(fun hh => hh' (.inr hh)),
    hq,hr,hh,hv n y h (by omega) (by omega) hq (by rw [hr]; exact Nat.le_mul_of_pos_left _ hp)⟩

/-- A low doubling quotient at the first decrease forces one strictly before it.
The size bound here is independent of the base when its quotient is bounded. -/
theorem TripleGrowth.offset_binary_early (hg : TripleGrowth) (b t : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ y, t≤y ∧ y<q*z ∧ Q 2 y≤b := by
  obtain ⟨s,hs⟩ := hg.index (price (t+2) b)
  refine ⟨t+2*s+6,?_⟩
  intro q z h hb hn
  by_cases ht : Q 2 (q*z-1)≤b
  · exact ⟨q*z-1,by omega,by omega,ht⟩
  have hh : ¬thin (q*z) (t+2) := by
    intro hw
    have hc := Nat.le_trans (Nat.le_of_lt h.loss) hb
    have hp := q_pos (by decide : 0<2) (by omega : 0<q*z)
    have ha := Nat.lt_of_lt_of_le (priced_step (by omega) hc (Nat.lt_of_not_ge ht))
      (Nat.mul_le_mul_left _ (hw.le (by omega)))
    have hm := Nat.mul_lt_mul_of_pos_left ha (by omega : 0<b)
    have h₁ := Nat.mul_le_mul_right (a (q*z)) hc
    rw [quot] at h₁
    have h₂ := term_mono (by omega : 3*(q*z/2)≤2*(q*z))
    have h₃ := hs (q*z/2) (by omega)
    rw [price,Nat.mul_assoc,Nat.mul_assoc] at h₃
    omega
  apply Classical.byContradiction
  intro he
  apply hh
  intro r y hr ho hy
  apply Nat.lt_of_not_ge
  intro hw
  have h₁ : 2*r*y=2*q*z := by rw [Nat.mul_assoc,Nat.mul_assoc 2 q,hy]
  have h₂ := h.best 2 r y ⟨twoPrime,hr,.inr ho⟩ (by omega) h₁
  rw [value,value,←hy] at h₂
  have he' := Nat.le_of_mul_le_mul_right h₂ (positive (by omega : 0<q*z))
  have := lt_index hr.large (by omega : 0<y)
  exact he ⟨y,by omega,by omega,Nat.le_trans he' hb⟩

theorem AboveTwo.offset_binary_odd (hg : AboveTwo) (hc : 2≤c) (b t : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ y, OffsetOddWitness (2*q*z) (c^6*b) c t y := by
  obtain ⟨u,hu⟩ := hg.offset_rich_odd hc b t
  obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b u
  refine ⟨w,?_⟩
  intro q z h hb hn
  obtain ⟨x,hx,hi,hq⟩ := hw q z h hb hn
  obtain ⟨y,_,hy⟩ := hu _ x h.before hx (by rw [Nat.mul_assoc];omega) hq
  exact ⟨y,hy⟩

theorem AboveTwo.offset_peak_odd (hg : AboveTwo) (hc : 2≤c) (k t : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → z≤k → w≤p*q*z →
      p=2 ∧ ∃ y, OffsetOddWitness (p*q*z) (c^6*a (2*k)) c t y := by
  obtain ⟨u,hu⟩ := hg.triples.peak_finite k
  obtain ⟨v,hv⟩ := hg.offset_binary_odd hc (a (2*k)) t
  refine ⟨u+2*v,?_⟩
  intro p q z h hl hz hn
  obtain ⟨rfl,_,hb⟩ := hu p q z h hl hz (by omega)
  exact ⟨rfl,hv q z h hb (by rw [Nat.mul_assoc] at hn;omega)⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_rich_odd
#print axioms A211384Rounding.TripleGrowth.offset_binary_early
#print axioms A211384Rounding.AboveTwo.offset_binary_odd
#print axioms A211384Rounding.AboveTwo.offset_peak_odd
