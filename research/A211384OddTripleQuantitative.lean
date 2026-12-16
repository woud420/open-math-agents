import A211384OddTripleFew

/-!
# An arbitrarily large decrease for fixed odd primes
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}
theorem Row.p3 (h : Row 3 q r B) (ho : 3<q) (hf : q≠37) (hx : ¬Exceptional 3 q) :
    Cost 3 q r B := by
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

theorem Row.p5 (h : Row 5 q r B) (ho : 9≤q) (hx : ¬Exceptional 5 q) :
    Cost 5 q r B := by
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

theorem Row.p7 (h : Row 7 q r B) (ho : 13≤q) : Cost 7 q r B := by
  by_cases h₁ : q=17
  · subst q
    exact h.p7q17
  by_cases h₂ : q=29
  · subst q
    exact h.p7q29
  exact h.seven ho h₁ h₂


theorem Row.loss (h : Row p q r B) (ho : p<q) (hx : ¬Exceptional p q) :
    Cost p q r B := by
  have hπ := h.op
  have hπ' := h.oq
  have hp := h.hp.two_le
  by_cases h₀ : q+2 < 2*p
  · exact h.close (by omega) ho h₀
  by_cases h₁ : 11≤p ∧ 560≤q
  · exact h.above h₁.1 ho h₁.2
  by_cases h₂ : 13≤p
  · exact h.short h₂ ho (by omega) (by omega)
  have h₃ : p≠9 := by rintro rfl;have := h.hp;revert this;decide
  rcases (show p=3 ∨ p=5 ∨ p=7 ∨ p=11 by omega) with rfl|rfl|rfl|rfl
  · by_cases hq : q=37
    · subst q
      exact h.p3q37
    exact h.p3 ho hq hx
  · exact h.p5 (by omega) hx
  · exact h.p7 (by omega)
  exact h.eleven (by omega) (by omega)

theorem alternative (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : ¬2∣p) (ho : p<q) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hb : 1≤B) :
    Below (2*(p*q*r)) r B ∨ (Exceptional p q ∧ Repeated p q r B) ∨ Cost p q r B := by
  by_cases he : Below (2*(p*q*r)) r B
  · exact .inl he
  have op : ¬2∣q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    have := hp.two_le
    omega
  have ht : Row p q r B := ⟨hp,hq,hr,hp',op,hr',hv,hw,he,hb⟩
  by_cases hx : Exceptional p q
  · by_cases hf : Repeated p q r B
    · exact .inr (.inl ⟨hx,hf⟩)
    exact .inr (.inr (ht.ten hf hx))
  exact .inr (.inr (ht.loss ho hx))

theorem large_decrease (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : ¬2∣p) (ho : p<q) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (hb : 1≤B)
    (hg : ∀ x y, r≤x → (10*q+1)*x≤(5*q)*y →
      (4*pair p q)^4*B^allowance q*a x < a y) :
    Below (2*(p*q*r)) r B ∨ (Exceptional p q ∧ Repeated p q r B) := by
  rcases alternative hp hq hr hp' ho hr' hv hw hb with h|h|h
  · exact .inl h
  · exact .inr h
  obtain ⟨x,y,e,L,h₁,_,h₂,_,_,he',hL,h⟩ := h
  have hk : 0 < pair p q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq hp hq]
    exact pos _ (Nat.mul_pos hp.pos hq.pos) : 0 < M (p*q)*pair p q)
  have ht : 0 < shared p q r :=
    Nat.gcd_pos_of_pos_left _ (hp.pos.trans_le (mult_lower hr.pos p))
  have hp₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hk (part_dvd hp hq r))) e
  have hp₁ := hp₀.trans (Nat.pow_le_pow_right (by omega) he')
  have hu := Nat.mul_le_mul hp₁ (Nat.pow_le_pow_right hb hL)
  exact ((hg _ _ h₁ h₂).not_ge ((Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)).trans
    (h.trans (Nat.mul_le_mul_right _ hu)))).elim

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.alternative
#print axioms A211384OddTriple.Weighted.large_decrease
