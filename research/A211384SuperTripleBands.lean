import A211384SuperTripleRows

/-!
# Simultaneous large quotient decreases on an interval

At a drop at 2pr we compare the squares on the scale three
with two doubling quotients. The three tests can be made
at arbitrary integers in three separate intervals.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
variable {s : ℕ}

theorem cost_comparison (h : Q x d ≤ B*Q x t) :
    a (x*d)*a t ≤ B*a (x*t)*a d := by
  have hh := Nat.mul_le_mul_right (a t) (Nat.mul_le_mul_right (a d) h)
  rwa [mul_Q,mul_right_comm (B*_),mul_assoc B, mul_Q] at hh

theorem band_bound (hp : 0<p) (hr : 0<r) (hu : p*r ≤ 3*l) (hv : 9*l ≤ 4*(p*r))
    (hls : l ≤ s) (hw : t ≤ 2*(p*r))
    (h : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)))
    (h₁ : Q 2 r ≤ B*Q 2 t) (h₂ : Q 2 r ≤ B*Q 2 s)
    (h₃ : Q 3 l ≤ B*Q 3 (3*l)) :
    a t ≤ C^2*B^3 * a (2*s) := by
  have ha := cost_comparison h₁
  have hb := cost_comparison h₂
  have hc := row_comparison (x:=3) (y:=3) (d:=l) h₃
  have hd := increasing.monotone (by omega : 2*t ≤ 4*(p*r))
  have hg := increasing.monotone (by omega : 3*3*l ≤ 4*(p*r))
  have hh := increasing.monotone hu
  have hi : a t ≤ B*C*a (p*r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (apos (by omega : 0<2*r)) (apos hr))
    calc
      _ = a (2*r)*a t*a r := by ring
      _ ≤ B*a (4*(p*r))*a r*a r := Nat.mul_le_mul_right _
        (ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)))
      _ = B*(a (4*(p*r))*a r)*a r := by ring
      _ ≤ B*(C*(a (2*r)*a (p*r)))*a r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = _ := by ring
  have hj : a (p*r) ≤ B^2*C*a (2*s) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (apos (Nat.mul_pos hp hr)) (apos hr))
    calc
      _ = a (p*r)*a (p*r)*a r := by ring
      _ ≤ a (3*l)*a (3*l)*a r := Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hh)
      _ ≤ B*a (4*(p*r))*a l*a r := Nat.mul_le_mul_right _
        (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)))
      _ = B*(a (4*(p*r))*a r)*a l := by ring
      _ ≤ B*(C*(a (2*r)*a (p*r)))*a l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ ≤ B*(C*(a (2*r)*a (p*r)))*a s := Nat.mul_le_mul_left _ (increasing.monotone hls)
      _ = B*C*a (p*r)*(a (2*r)*a s) := by ring
      _ ≤ B*C*a (p*r)*(B*a (2*s)*a r) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  exact hi.trans ((Nat.mul_le_mul_left _ hj).trans_eq (by ring))


theorem even_bands (hp : p.Prime) (G B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(2*p*r)) ≤ G*M (2*p*r) →
      (∀ t, 27*(p*r) ≤ 14*t → t < 2*(p*r) → B*Q 2 t < Q 2 r) ∨
      (∀ s, 17*(p*r) ≤ 42*s → 42*s ≤ 20*(p*r) → B*Q 2 s < Q 2 r) ∨
      (∀ l, p*r ≤ 3*l → 42*l ≤ 17*(p*r) → B*Q 3 (3*l) < Q 3 l) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (above_two ((G*a (2*p))^2*B^3) 81 40 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (2*m)] with r hr hq ha
  by_contra! h
  obtain ⟨⟨t,ht,h₁,h₂⟩,⟨s,hs,h₃,h₄⟩,l,hl,h₅,h₆⟩ := h
  have hpm := Nat.le_mul_of_pos_left r hp.pos
  have hc := cost Nat.prime_two hp hq ha
  rw [show 2*(2*p*r)=4*(p*r) by ring] at hc
  exact (hm (2*s) (by omega) t (by omega)).not_ge
    (band_bound hp.pos hq.pos hl (by omega) (by omega) h₁.le hc h₂ h₄ h₆)

theorem even_bands_drop (hp : p.Prime) (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) →
      (∀ t, 27*(p*r) ≤ 14*t → t < 2*(p*r) → B*Q 2 t < Q 2 r) ∨
      (∀ s, 17*(p*r) ≤ 42*s → 42*s ≤ 20*(p*r) → B*Q 2 s < Q 2 r) ∨
      (∀ l, p*r ≤ 3*l → 42*l ≤ 17*(p*r) → B*Q 3 (3*l) < Q 3 l) := by
  filter_upwards [even_bands hp 4 B] with r h hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hp.two_le) hr.two_le
  exact h hr (two_m (by omega) hv hw)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.band_bound
#print axioms SuperGrowth.Triple.even_bands
#print axioms SuperGrowth.Triple.even_bands_drop
