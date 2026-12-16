import A211384SuperTriplePrescribed

/-!
# A decrease at scale three or simultaneous decreases at scale five

At a drop at 6r, compare the squares of terms on the two scales.
If Q₃(3r) is not much smaller than Q₃(r), all the inequalities
at scale five hold on an interval of length about 2r/25.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
variable {s : ℕ}

theorem two_squares (hr : 0<r) (hs : 2*r≤5*s) (hu : 25*s≤12*r)
    (ha : a (12*r)*a r ≤ C*(a (2*r)*a (3*r)))
    (h₃ : Q 3 r ≤ B*Q 3 (3*r)) (h₅ : Q 5 s ≤ B*Q 5 (5*s)) :
    a r ≤ (B*C)^2 * a s := by
  have h₁ := row_comparison (x:=3) (y:=3) (d:=r) h₃
  have h₂ := row_comparison (x:=5) (y:=5) (d:=s) h₅
  have h₄ := increasing.monotone (by omega : 3*3*r≤12*r)
  have h₆ := increasing.monotone (by omega : 5*5*s≤12*r)
  have h₇ : a (3*r) ≤ B*C*a (2*r) := by
    apply Nat.le_of_mul_le_mul_right _ (apos (show 0<3*r by omega))
    calc
      _ ≤ _ := h₁
      _ ≤ B*a (12*r)*a r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₄)
      _ = B*(a (12*r)*a r) := by ring
      _ ≤ B*(C*(a (2*r)*a (3*r))) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (apos (show 0<2*r by omega)) 2)
  calc
    _ ≤ a (5*s)^2*a r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (increasing.monotone hs) 2)
    _ ≤ B*a (12*r)*a s*a r := Nat.mul_le_mul_right _
      ((by rw [sq]; exact h₂ : a (5*s)^2 ≤ B*a (5*5*s)*a s).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₆)))
    _ = B*(a (12*r)*a r)*a s := by ring
    _ ≤ B*(C*(a (2*r)*a (3*r)))*a s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
    _ ≤ B*(C*(a (2*r)*(B*C*a (2*r))))*a s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₇)))
    _ = _ := by ring

theorem six_interval (B G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (12*r) ≤ G*M (6*r) →
      B*Q 3 (3*r)<Q 3 r ∨
        (∀ s, 2*r≤5*s → 25*s≤12*r → B*Q 5 (5*s)<Q 5 s) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (above_two ((B*(G*a (2*3)))^2) 25 12 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (5*m)] with r hr hq ha
  by_cases h : B*Q 3 (3*r)<Q 3 r
  · exact .inl h
  have hc := cost Nat.prime_two Nat.prime_three hq
    (show a (2*(2*3*r)) ≤ G*M (2*3*r) by rwa [show 2*(2*3*r)=12*r by omega])
  rw [show 2*(2*3*r)=12*r by omega] at hc
  right
  intro s hs hu
  by_contra! h'
  exact (hm s (by omega) r hu).not_ge (two_squares hq.pos hs hu hc (by omega) h')

theorem six_interval_drop (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (6*r)=2 → 2 < Q 2 (6*r-1) →
      B*Q 3 (3*r)<Q 3 r ∨
        (B*Q 2 (5*r)<Q 2 r ∧
          ∀ s, 2*r≤5*s → 25*s<12*r → B*Q 5 (5*s)<Q 5 s) := by
  filter_upwards [six_interval B 4,six_prescribed B] with r h h' hr hv hw
  have hp := hr.two_le
  have ha := two_m (by omega) hv hw
  rw [show 2*(6*r)=12*r by omega] at ha
  rcases h hr ha with h|h
  · exact .inl h
  rcases h' hr hv hw with h'|h'
  · exact .inr ⟨h',fun s hs hu => h s hs hu.le⟩
  exact .inl h'

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.two_squares
#print axioms SuperGrowth.Triple.six_interval
#print axioms SuperGrowth.Triple.six_interval_drop
