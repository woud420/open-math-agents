import A211384Jump17After
import A211384ProngClimb

/-!
# A reset at 2r−1 would need three prime factors
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C : ℕ}

private def check (i : ℕ) : List ℕ → Bool
  | [] => decide (9216 ≤ i)
  | j::xs => decide (i≤j ∧ j≤2500000 ∧ table5 j ≤ 24*table5 i) && check j xs

private theorem check_sound {i : ℕ} {xs : List ℕ}
    (h : check i xs=true) (hi : 0 < i) (hl : i < n) (hu : n≤9216) :
    a n ≤ 24*a (n-1) := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (9216 ≤ i)=true from h);omega
  | cons j xs ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hj,hb,ha⟩,hh⟩ := h
    by_cases hn : n≤j
    · rw [table_eq j (by omega) hb,table_eq i hi (by omega)] at ha
      exact (increasing.monotone hn).trans
        (ha.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))
    exact ih hh (by omega) (by omega)

set_option maxHeartbeats 30000000 in
theorem early (hl : 192<n) (hu : n≤9216) : a n ≤ 24*a (n-1) :=
  check_sound (i:=192) (xs:=[309,449,659,875,1139,1409,1763,2279,2659,2939,3497,4223,5123,
      5459,5719,6449,8087,8849,9216]) (by decide +kernel) (by decide) hl hu

def Reset (n : ℕ) : Prop :=
  a n=M n ∧ 24*a (n-1)<a n ∧
  (∀ p k : ℕ, p.Prime → n≠p^k) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → n≠p*q)

theorem reset_step (he : ¬Decrease N) (hn : 192<n) (hl : n<N)
    (h : 24*a (n-1)<a n) : Reset n := by
  have hg := greedy n (by omega)
  have hj := low_multiplier (n:=n) (by omega) (by omega)
  refine ⟨by omega,h,no_power (by omega) (by omega),?_⟩
  have hm : 9216<n := by_contra fun hy => h.not_ge (early hn (by omega))
  rintro p q hp hq rfl
  have hs : 7*a (p*q) ≤ 8*a (p*q-1) := by
    by_cases hu : 97≤q
    · exact A211384Short.Mid.smooth_pair he hp hq hu hl
    have hu' : 97≤p := by
      by_contra! h₀
      have := Nat.mul_le_mul (show p≤96 by omega) (show q≤96 by omega)
      omega
    rw [mul_comm p q] at hl ⊢
    exact A211384Short.Mid.smooth_pair he hq hp hu' hl
  omega

theorem neighbors (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (ho' : q<r) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    Burst p r ∨ Burst q r ∨
    Smaller p q r p q (r-1) 384 ∧
    Smaller p q r p q (2*r-2) 24 ∧
    (Smaller p q r p q (2*r-1) 1 ∨ Reset (2*r-1)) := by
  by_cases hb : Burst p r
  · exact .inl hb
  by_cases hc : Burst q r
  · exact .inr (.inl hc)
  have hq' := middle_size hp hq hr ho hv he
  have hqo : ¬2∣q := by have := hq.eq_two_or_odd;omega
  have h₁ := alternative hp hq hr (ho.trans ho').ne ho'.ne hv he
  refine .inr (.inr ⟨h₁.resolve_right (not_or.mpr ⟨hb,hc⟩),
    shifted hp hq hr ho' hqo (by omega) (ho.trans ho') hv he hb hc (by omega) (by omega) (k:=1) (by rw [show 2*(r-1)=2*r-2 by omega,one_mul]) (by decide),?_⟩)
  by_cases hh : a (2*r-1)≤24*a (2*r-2)
  · exact .inl (shifted hp hq hr ho' hqo (by omega) (ho.trans ho') hv he hb hc (by omega) (by omega) (k:=24)
      (by rwa [show 2*(r-1)=2*r-2 by omega]) (by decide))
  have := Nat.le_mul_of_pos_left r (Nat.mul_pos hp.pos hq.pos)
  exact .inr (reset_step he (by omega) (by omega) (by rwa [show 2*r-1-1=2*r-2 by omega,lt_iff_not_ge]))

end A211384Jump17
#print axioms A211384Jump17.early
#print axioms A211384Jump17.reset_step
#print axioms A211384Jump17.neighbors
