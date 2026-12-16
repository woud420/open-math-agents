import A211384OddTriplePairs
import A211384OddTripleSmall
import A211384OddTripleThree

/-!
# Odd prime decreases for all but ten pairs
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

def Exceptional (p q : ℕ) : Prop :=
  (p=3 ∧ (q=5 ∨ q=7 ∨ q=11 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29)) ∨
  (p=5 ∧ (q=11 ∨ q=13 ∨ q=17))

theorem Row.p3 (h : Row 3 q r) (ho : 3<q) (hf : q≠37) (hx : ¬Exceptional 3 q) :
    Loss 3 q r := by
  by_cases h₁ : q=13
  · subst q
    exact h.p3q13
  by_cases h₂ : q=31
  · subst q
    exact h.p3q31
  by_cases h₃ : q=97
  · subst q
    exact h.p3q97
  apply h.three _ h₃
  have h₂' := h.oq
  have ht : ∀ u : ℕ, u≤40 → u.Prime → 3<u → ¬Exceptional 3 u → u≠13 → u≠31 → u=37 := by
    intro u hu
    interval_cases u <;> unfold Exceptional <;> decide
  by_contra! hh
  exact hf (ht q (by omega) h.hq ho hx h₁ h₂)

theorem Row.p5 (h : Row 5 q r) (ho : 9≤q) (hx : ¬Exceptional 5 q) :
    Loss 5 q r := by
  by_cases h₁ : q=23
  · subst q
    exact h.p5q23
  by_cases h₂ : q=41
  · subst q
    exact h.p5q41
  by_cases h₃ : q=43
  · subst q
    exact h.p5q43
  unfold Exceptional at hx
  exact h.five ho (by omega) (by omega) (by omega) h₁ h₂ h₃

theorem Row.p7 (h : Row 7 q r) (ho : 13≤q) : Loss 7 q r := by
  by_cases h₁ : q=17
  · subst q
    exact h.p7q17
  by_cases h₂ : q=29
  · subst q
    exact h.p7q29
  exact h.seven ho h₁ h₂

theorem Row.loss (h : Row p q r) (ho : p<q)
    (hx : ¬Exceptional p q) (hf : p=3 → q≠37) : Loss p q r := by
  have hπ := h.op
  have hπ' := h.oq
  have hp := h.hp.two_le
  by_cases h₀ : q+2 < 2*p
  · refine ⟨p,le_rfl,ho.le,le_of_not_gt fun hh => h.he ?_⟩
    have ht := ((nearby h.hp h.hq h.hr h.or' h.hv h.hw (by omega) (by omega) h₀)
      (hh.le.trans (Nat.mul_le_mul_left _ (increasing.monotone
        (Nat.mul_le_mul_right r (show 2*p+1≤2*q-3 by omega))))))
    exact ht.below h.hp h.hq h.op h.oq
  by_cases h₁ : 13≤p
  · exact ⟨q,ho.le,le_rfl,(large_growth h.hp h.hq h.hr h₁ (by omega)
      h.or' h.hv h.hw h.he).le⟩
  have h₂ : p≠9 := by rintro rfl;have := h.hp;revert this;decide
  rcases (show p=3 ∨ p=5 ∨ p=7 ∨ p=11 by omega) with rfl|rfl|rfl|rfl
  · exact h.p3 ho (hf rfl) hx
  · exact h.p5 (by omega) hx
  · exact h.p7 (by omega)
  exact h.eleven (by omega)

theorem Row.rare (h : Row 3 37 r) :
    shared 3 37 r^3*a (7*r) ≤ (4*part 3 37 r)^3*a (3*r) := by
  have hp := h.wp (by decide : 0<3)
  have hp' := h.wp (by decide : 0<7)
  have hc := Nat.pow_pos h.cpos (n:=3)
  have hg := Nat.pow_pos h.gpos (n:=3)
  have h₀ := (Real.log_le_log_iff
    (by exact_mod_cast Nat.mul_pos hg hp' : (0:ℝ) < ((shared 3 37 r^3*a (7*r) : ℕ) : ℝ))
    (by exact_mod_cast Nat.mul_pos hc hp : (0:ℝ) < (((4*part 3 37 r)^3*a (3*r) : ℕ) : ℝ)))
  suffices h₁ : Real.log ((shared 3 37 r^3*a (7*r) : ℕ) : ℝ) ≤
      Real.log (((4*part 3 37 r)^3*a (3*r) : ℕ) : ℝ) by
    exact_mod_cast h₀.mp h₁
  rw [logmul hg hp',logmul hc hp,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hh := h.p3q37
  unfold w price at hh
  linarith

theorem all_but_ten (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : ¬2∣p) (ho : p<q) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hx : ¬Exceptional p q) :
    Below (2*(p*q*r)) r ∨
    ∃ k e, p≤k ∧ k≤q ∧ (e=2 ∨ (e=3 ∧ p=3 ∧ q=37 ∧ k=3)) ∧
      shared p q r^e*a ((2*k+1)*r) ≤ (4*part p q r)^e*a (k*r) := by
  by_cases h : Below (2*(p*q*r)) r
  · exact .inl h
  have op : ¬2∣q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    have := hp.two_le
    omega
  have ht : Row p q r := ⟨hp,hq,hr,hp',op,hr',hv,hw,h⟩
  right
  by_cases hf : p=3 ∧ q=37
  · obtain ⟨rfl,rfl⟩ := hf
    exact ⟨3,3,le_rfl,by decide,.inr ⟨rfl,rfl,rfl,rfl⟩,ht.rare⟩
  obtain ⟨k,hk,hk',hh⟩ := ht.loss ho hx (by tauto)
  exact ⟨k,2,hk,hk',.inl rfl,hh⟩

end A211384OddTriple
#print axioms A211384OddTriple.all_but_ten
#print axioms A211384OddTriple.Row.loss
#print axioms A211384OddTriple.Row.rare
