import A211384Jump17Band
import A211384APFourGrowth
import A211384ShortFreeNine

/-!
# Every low doubling quotient gives a whole interval of earlier falls
This statement uses only monotonicity, divisibility, and the proved universal
fourfold lower bound. No growth assumption or prime factorization is needed.
-/

namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 1500000
set_option maxRecDepth 48000
variable {n p q x y z t L H C b c : ℕ}

def Falls (n p b c t : ℕ) : Prop :=
  n ≤ p*(b*t) ∧ p*(c*t)<2*n ∧ mult p (c*t) < mult p (b*t)

def Wide (n p b c L H : ℕ) : Prop :=
  ∀ t, L*n ≤ 1000*t → 1000*t ≤ H*n → Falls n p b c t

theorem wide_or_short (hv : mult 2 n=2)
    (hl : 1000 ≤ p*b*L) (hu : p*c*H < 2000) (hn : 0<n)
    (hf : ¬ Wide n p b c L H) :
    ∃ t, L*n≤1000*t ∧ 1000*t≤H*n ∧ a (c*t)<2*a (b*t) := by
  by_contra! h
  apply hf
  intro t ht ht'
  have h₁ : n ≤ p*(b*t) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<1000)
    calc
      _ ≤ p*b*L*n := Nat.mul_le_mul_right _ hl
      _ = p*b*(L*n) := by ring
      _ ≤ p*b*(1000*t) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  have h₂ : p*(c*t)<2*n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=1000)
    calc
      _ = p*c*(1000*t) := by ring
      _ ≤ p*c*(H*n) := Nat.mul_le_mul_left _ ht'
      _ = p*c*H*n := by ring
      _ < _ := (Nat.mul_lt_mul_of_pos_right hu hn).trans_eq (by ring)
  refine ⟨h₁,h₂,?_⟩
  have h₀ := increasing h₂
  rw [mult_eq 2 n,hv] at h₀
  have h₃ := h₀.trans_le (Nat.mul_le_mul_left 2 (increasing.monotone h₁))
  rw [mult_eq p (b*t), mult_eq p (c*t),mul_left_comm 2] at h₃
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ (h t ht ht')).trans_lt h₃)

theorem absolute_bands (hn : 7≤n) (hv : mult 2 n=2) :
    Wide n 11 4 7 23 24 ∨ Wide n 7 4 7 36 39 ∨ Wide n 5 4 7 55 57 := by
  have hs := low_double hn hv
  by_contra! h
  obtain ⟨x,hx,hx',hh⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.1
  obtain ⟨y,hy,hy',hi⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.2.1
  obtain ⟨z,hz,hz',hj⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.2.2
  have h₁ := (increasing.monotone (show 4*y≤7*x by omega)).trans hh.le
  have h₂ := (increasing.monotone (show 4*z≤7*y by omega)).trans
    (hi.le.trans (Nat.mul_le_mul_left _ h₁))
  have h₃ := (increasing.monotone (show 4*(4*x)≤7*z by omega)).trans_lt
    (hj.trans_le (Nat.mul_le_mul_left _ h₂))
  have h₄ := Nat.mul_le_mul_right (a (4*x)) (A211384AP.Four.fourth_growth (m:=4*x) (by omega))
  rw [←mult_eq] at h₄
  omega

theorem close_bands (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    Wide n 13 2 3 40 44 ∨ Wide n 11 2 3 58 60 ∨
      Wide n 7 2 3 82 84 ∨ Wide n 5 2 3 120 122 := by
  have hs := low_double hn hv
  by_contra! h
  obtain ⟨u,hu,hu',hg⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.1
  obtain ⟨x,hx,hx',hh⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.2.1
  obtain ⟨y,hy,hy',hi⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.2.2.1
  obtain ⟨z,hz,hz',hj⟩ := wide_or_short hv (by decide) (by decide) (by omega) h.2.2.2
  have h₀ := (increasing.monotone (show 2*x≤3*u by omega)).trans hg.le
  have h₁ := (increasing.monotone (show 2*y≤3*x by omega)).trans
    (hh.le.trans (Nat.mul_le_mul_left _ h₀))
  have h₂ := (increasing.monotone (show 2*z≤3*y by omega)).trans
    (hi.le.trans (Nat.mul_le_mul_left _ h₁))
  have h₃ := (increasing.monotone (show 4*(2*u)≤3*z by omega)).trans_lt
    (hj.trans_le (Nat.mul_le_mul_left _ h₂))
  have h₄ := Nat.mul_le_mul_right (a (2*u))
    (A211384Short.four_eighteen (m:=2*u) (by omega) (by omega) he)
  rw [←mult_eq] at h₄
  omega

end A211384Jump17
#print axioms A211384Jump17.wide_or_short
#print axioms A211384Jump17.absolute_bands
#print axioms A211384Jump17.close_bands
