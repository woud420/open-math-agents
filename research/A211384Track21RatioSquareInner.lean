import A211384Track21RatioSquareOuter
import A211384Track20LargerOdd

/-!
# Strict comparisons also apply before a product with equal quotients
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem flat_dilate (he : ¬Decrease N) (ht : p*q*z<N)
    (hf : mult q (p*z)=mult q z) (hx : 1<x) (hi : 0< i) (hy : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z)
    (ha : p*z≤ i*t) (hb : q*z≤y*x) (hk : x=k*t) :
    mult k (i*t)*a z<a x := by
  have h₀ := super he hi hy hx ho (hu.trans ht)
  have h₁ := Nat.mul_le_mul_left (mult k (i*t)) (increasing.monotone ha)
  rw [←mult_eq,mul_left_comm k i,←hk] at h₁
  have h₂ := (Nat.mul_le_mul h₁ (increasing.monotone hb)).trans h₀
  have h₃ := h₂.trans_lt (Nat.mul_lt_mul_of_pos_right (increasing hu) (pos _ (by omega)))
  have h₄ : a (p*z)*a (q*z)=a (p*q*z)*a z := by
    rw [mul_comm p q,mul_assoc,mult_eq q (p*z),hf,mult_eq q z]
    ring
  rw [mul_assoc,h₄,mul_left_comm] at h₃
  exact Nat.lt_of_mul_lt_mul_left h₃

set_option exponentiation.threshold 5000

theorem flat_anchor : 2^220< mult 2 1250000 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a 1250000)
  rw [←mult_eq,←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem flat_square_inner (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho' : ¬2∣q)
    (hf : mult q (p*p)=mult q p)
    (hl : 5000000<p*p) (hu : q*p≤5000000) : False := by
  have hq₀ : 3≤q := by have := hq.two_le;omega
  have hq₁ : q≤p := le_of_not_gt fun h => hl.not_ge
    ((Nat.mul_le_mul_right _ h.le).trans hu)
  have hn : 3*(p*p)<N := by
    rw [mul_comm p q,mul_assoc] at ht
    exact (Nat.mul_le_mul_right _ hq₀).trans_lt ht
  have h₀ : mult 3 (p*p)≤ mult q p := by
    rw [←hf]
    exact (mult_increasing (Nat.mul_pos hp.pos hp.pos)).monotone hq₀
  by_cases hh : 70768≤p
  · have h₁ := (by decide : 5007974400≤70768*70768).trans (Nat.mul_le_mul hh hh)
    have h₂ := (high_three_far he hn.le h₁).trans_le h₀
    have h₃ := Nat.le_mul_of_pos_right (mult q p) (pos _ hp.pos)
    rw [←mult_eq] at h₃
    exact (h₂.trans_le h₃).not_ge ((increasing.monotone hu).trans cap_five_million)
  by_cases h : q=3
  · subst q
    have h₁ := high_three_double he hn.le (by decide : 1<1250000) (by omega)
    exact (flat_anchor.trans h₁).not_ge (h₀.trans (high_cap_three hp.two_le (by omega)))
  by_cases hs : q≤8
  · have hv : 4*(p*p)<N := by
      rw [mul_comm p q,mul_assoc] at ht
      exact (Nat.mul_le_mul_right _ (by omega : 4≤q)).trans_lt ht
    have h₁ := (far_q4 he hv (by omega)).trans_le
      (show mult 4 (p*p)≤ mult q p by rw [←hf];exact
        (mult_increasing (Nat.mul_pos hp.pos hp.pos)).monotone (by omega))
    have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (pos _ hp.pos)
    rw [←mult_eq] at h₂
    exact h₂.not_ge (((increasing.monotone (Nat.mul_le_mul_right p hs)).trans
      (eight_cap hp.two_le (by omega))).trans (Nat.mul_le_mul_right _ (by decide +kernel)))
  obtain ⟨i,y,hi,ho,hy,ha,hb,hc⟩ := fit_eight hq (by omega) hq₁
  have hw : i*y*(4*(2*p))<p*q*p := by
    rw [←mul_assoc 4 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc hp.pos
  have ha' : p*p≤ i*(2*p) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ha
  have hb' : q*p≤y*(4*(2*p)) := by rw [←mul_assoc 4 2,←mul_assoc];exact Nat.mul_le_mul_right _ hb
  have h₁ := flat_dilate he ht hf (by have := hp.pos;omega) hi hy
    (.inl ho) hw ha' hb' rfl
  have h₂ : 4*(i*(2*p))<N := by
    apply lt_of_le_of_lt _ (hw.trans ht)
    rw [show i*y*(4*(2*p))=y*(4*(i*(2*p))) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := Nat.mul_le_mul_right (a p) (high_four he (by omega) h₂.le)
  rw [←mul_assoc 4 2] at h₁
  exact (h₃.trans_lt h₁).not_ge (eight_cap hp.two_le (by omega))

end A211384Track20
#print axioms A211384Track20.flat_dilate
#print axioms A211384Track20.flat_anchor
#print axioms A211384Track20.flat_square_inner
