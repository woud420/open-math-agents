import A211384Track22OffsetLSeventeenLast
import A211384Track22FourBoundMixedTotal

/-!
# Predecessor test for a seventeenfold multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure SeventeenTrial (n b x w : Nat) : Prop where
  band : OddBand n b (17*x)
  big : ∀ p, Factor x p → p≠17 → 35≤p
  spare : ∀ i j k, ∃ s, Factor x s ∧ s≠17 ∧ s≠i ∧ s≠j ∧ s≠k
  spread : DivSpread (17*x)
  lower : 100≤w
  gap : ∀ y z, w≤y → y+4≤z → z≤2*y → 2*z<n → Q 2 y≤b → Q 2 z≤b → False
  previous : ∀ y, y∣x → w≤y → (∃ p q r, FoSupported p q r y) →
    Q 2 (y-1)≤b ∧ Q 2 (17*y-1)≤b
  residue : x%3=2
  large : ∃ u, Factor x u ∧ 100*w≤u

theorem SeventeenTrial.pos (f : SeventeenTrial n b x w) : 0<x := by
  have := f.band.low.1
  omega

theorem SeventeenTrial.third (f : SeventeenTrial n b x w) (hd : d∣x) : ¬3∣d :=
  fun he => Nat.not_le_of_lt (by decide : 3<35)
    (f.big 3 ⟨threePrime,Nat.dvd_trans he hd⟩ (by decide))

theorem SeventeenTrial.rule (f : SeventeenTrial n b x w)
    (hu : 20≤u) (hw : 2*w≤u*p) (hh : p<q) (hl : q≤6*p)
    (he : q≠3*p) (h₁ : u*p∣17*x) (h₂ : u*q∣17*x)
    (ho : ¬3∣u*q) (hb : Q 2 (u*q-1)≤b) : u*q%3=2 := by
  have h₀ := f.lower
  have hv := Nat.mul_le_mul_left u (by omega : p+1≤q)
  rw [Nat.mul_add,Nat.mul_one] at hv
  have ha := Nat.mul_le_mul_left u hl
  rw [Nat.mul_left_comm u 6] at ha
  have ha₁ := f.band.part h₁ (by omega)
  have ha₂ := f.band.part h₂ (by omega)
  have ha₃ := ha₂.2.1
  have hi : 2*(u*p)<u*q := Nat.lt_of_not_ge fun hs =>
    f.gap _ _ (by omega) (by omega) hs ha₃ ha₁.2.2 ha₂.2.2
  by_cases hh' : u*q%3=2
  · exact hh'
  have hc := f.band.before.low_div (by omega : 3∣u*q-1) (by decide) (by omega) (by omega) hb
  by_cases hz : q<3*p
  · have := Nat.mul_le_mul_left u (by omega : q+1≤3*p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 3] at this
    exact False.elim (f.gap _ _ (by omega) (by omega) (by omega) (by omega) hc ha₁.2.2)
  have := Nat.mul_le_mul_left u (by omega : 3*p+1≤q)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 3] at this
  exact False.elim (f.gap _ _ (by omega) (by omega) (by omega) (by omega) ha₁.2.2 hc)

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.pos
#print axioms A211384Rounding.SeventeenTrial.third
#print axioms A211384Rounding.SeventeenTrial.rule
