import A211384SuperTripleRows

/-!
# Drops at 2pr force a large decrease in a list of three places

The indices of the tested quotients are fixed multiples of r,
including when p = 5. The allowable constant loss can be chosen
arbitrarily before taking r large.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

theorem ceil_rows (hp : 3 ≤ p) (hp' : p≠4) : Rows p ((p+2)/3) (2*p-1) := by
  unfold Rows
  by_cases h : p<10
  · interval_cases p <;> omega
  omega

theorem exact_rows (hp : p.Prime) (hs : Rows p l t) (B G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(2*p*r)) ≤ G*M (2*p*r) → LowRow r l t B := by
  obtain ⟨hu,hv,hw,ht⟩ := hs
  have hp' := hp.two_le
  have hl : 0<2*l := by omega
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two ((G*a (2*p))^2*B^3) t (2*l)
    hl (by omega))
  filter_upwards [eventually_ge_atTop m] with r hr hr' ha
  apply rows_force hp hr' ⟨hu,hv,hw,ht⟩ ha
  rw [←mul_assoc 2 l]
  exact hm (2*l*r) (hr.trans (Nat.le_mul_of_pos_left _ hl)) (t*r) (by ring_nf; exact le_rfl)

theorem drop_rows (hp : p.Prime) (hs : Rows p l t) (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) →
      LowRow r l t B := by
  filter_upwards [exact_rows hp hs B 4] with r h hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hp.two_le) hr.two_le
  exact h hr (two_m (by omega) hv hw)

theorem even_prescribed (hp : p.Prime) (hp' : 3 ≤ p) (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) →
      LowRow r ((p+2)/3) (2*p-1) B :=
  drop_rows hp (ceil_rows hp' (fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp))) B

theorem six_prescribed (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (6*r)=2 → 2 < Q 2 (6*r-1) →
      B*Q 2 (5*r) < Q 2 r ∨ B*Q 3 (3*r) < Q 3 r := by
  filter_upwards [even_prescribed Nat.prime_three le_rfl (B+1)] with r h hr hv hw
  change Q 2 (2*3*r)=2 at hv
  change 2 < Q 2 (2*3*r-1) at hw
  have h' : LowRow r 1 5 (B+1) := h hr hv hw
  unfold LowRow at h'
  simp only [one_mul, Nat.add_mul] at h'
  omega

theorem ten_prescribed (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (10*r)=2 → 2 < Q 2 (10*r-1) →
      B*Q 2 (9*r) < Q 2 r ∨ B*Q 2 (2*r) < Q 2 r ∨ B*Q 3 (6*r) < Q 3 (2*r) := by
  filter_upwards [even_prescribed (by decide : Nat.Prime 5) (by decide) B] with r h hr hv hw
  have h' : LowRow r 2 9 B := h hr hv hw
  rwa [LowRow,show 3*(2*r)=6*r by omega] at h'

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.exact_rows
#print axioms SuperGrowth.Triple.even_prescribed
#print axioms SuperGrowth.Triple.six_prescribed
#print axioms SuperGrowth.Triple.ten_prescribed
