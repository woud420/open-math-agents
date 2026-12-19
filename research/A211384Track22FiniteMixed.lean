import A211384Track22OffsetLEvenFinite
import A211384Track22FiniteLayout
import A211384Track22FiniteSmooth
import A211384Track22FourOddDistinct

/-!
# A bounded prime and an arbitrarily large prime in one odd reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure MixedJump (n b c t v y : Nat) extends OffsetOddWitness n b c t y where
  small : ∃ p, Factor y p ∧ 7≤p ∧ p<v
  big : ∃ p, Factor y p ∧ t≤p
  four : ∃ p q r s, Factor y p ∧ Factor y q ∧ Factor y r ∧ Factor y s ∧
    7≤p ∧ p<q ∧ q<r ∧ r<s ∧ p*(q*(r*s))∣y
  upper : ∀ l, PrimesOver l v → l.prod∣y → l.length≤4

theorem finite_mixed_jump (b : Nat) :
    ∃ v, ∀ t, ∃ w, ∀ n y c, Prior n → w≤y → OffsetOddWitness n b c t y →
      MixedJump n b c t v y := by
  obtain ⟨u,hu⟩ := finite_rough b 1
  obtain ⟨i,hi⟩ := finite_four b
  refine ⟨u+i+8,?_⟩
  intro t
  obtain ⟨j,hj⟩ := finite_smooth_bound b t
  rcases above_or_bounded with hg|⟨w,hw⟩
  · obtain ⟨k,hk⟩ := hg.odd_four_distinct b 1
    refine ⟨j+k+2,?_⟩
    intro n y c h hy ha
    have hh : OddBand n b y := ⟨h,⟨by omega,ha.early,ha.low⟩,ha.odd⟩
    have h₁ : ¬ AllOver u y := fun hf =>
      Nat.not_le_of_lt (hu n y hh hf) (by rw [Nat.one_mul,ha.exactReset])
    have h₂ : ∃ p, Factor y p ∧ p<u := by
      apply Classical.byContradiction
      exact fun he => h₁ (fun p hp => Nat.le_of_not_lt fun hl => he ⟨p,hp,hl⟩)
    obtain ⟨p,hp,hl⟩ := h₂
    have hp' : 7≤p := by
      have := hp.prime.large
      have h₂ : ¬2∣p := fun hd => ha.odd (Nat.dvd_trans hd hp.dvd)
      have h₃ : ¬3∣p := fun hd => ha.three (Nat.dvd_trans hd hp.dvd)
      have h₅ : ¬5∣p := fun hd => ha.five (Nat.dvd_trans hd hp.dvd)
      have h₄ : p≠3 := fun he => ha.three (he ▸ hp.dvd)
      have h₆ : p≠5 := fun he => ha.five (he ▸ hp.dvd)
      omega
    refine ⟨ha,⟨p,hp,hp',by omega⟩,?_,hk n y h (by omega) ha.early ha.odd ha.low
      (by rw [Nat.one_mul,ha.exactReset]),?_⟩
    · apply Classical.byContradiction
      intro he
      have hs : Smooth y t := fun p hp hd =>
        Nat.lt_of_not_ge fun hl => he ⟨p,⟨hp,hd⟩,hl⟩
      have := hj n y y h (by omega) ha.early ha.low (Nat.dvd_refl _) hs
      omega
    intro l h₁ h₂
    exact hi n y l hh (fun p hp => ⟨(h₁ p hp).1,by have := (h₁ p hp).2;omega⟩) h₂
  refine ⟨w,?_⟩
  intro n y c h hy ha
  have := hw _ h
  have := ha.early
  omega


theorem finite_low_mixed (hc : 2≤c) (b : Nat) :
    ∃ v, ∀ t, ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, y≤x ∧ MixedJump n (c^6*b) c t v y := by
  obtain ⟨v,hv⟩ := finite_mixed_jump (c^6*b)
  refine ⟨v,?_⟩
  intro t
  obtain ⟨u,hu⟩ := hv t
  obtain ⟨w,hw⟩ := finite_low_odd hc b (u+t)
  refine ⟨w,?_⟩
  intro n x h hx hn hl
  obtain ⟨y,hi,hy⟩ := hw _ _ h hx hn hl
  have := hy.large
  refine ⟨y,hi,hu n y c h (by omega) ?_⟩
  obtain ⟨p,q,r,hp,hq,hr,hd⟩ := hy.distinct
  have lower (i) (hh : LargeDeletion y (u+t) i) : LargeDeletion y t i := by
    obtain ⟨h₁,z,h₂,h₃⟩ := hh
    exact ⟨h₁,z,h₂,by omega⟩
  exact ⟨by omega,hy.early,hy.odd,hy.three,hy.five,hy.low,hy.exactReset,hy.jump,
    p,q,r,lower p hp,lower q hq,lower r hr,hd⟩

theorem finite_binary_mixed (hc : 2≤c) (b : Nat) :
    ∃ v, ∀ t, ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ y, MixedJump (2*q*z) (c^6*b) c t v y := by
  obtain ⟨v,hv⟩ := finite_low_mixed hc b
  refine ⟨v,?_⟩
  intro t
  obtain ⟨u,hu⟩ := hv t
  rcases above_or_bounded with hg|⟨w,hw⟩
  · obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b u
    refine ⟨w,?_⟩
    intro q z h hl hn
    obtain ⟨x,hx,hi,hq⟩ := hw q z h hl hn
    obtain ⟨y,_,hy⟩ := hu _ x h.before hx (by rw [Nat.mul_assoc];omega) hq
    exact ⟨y,hy⟩
  refine ⟨w+1,?_⟩
  intro q z h _ hx
  have := hw _ h.before
  rw [Nat.mul_assoc] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_mixed_jump
#print axioms A211384Rounding.finite_low_mixed
#print axioms A211384Rounding.finite_binary_mixed
