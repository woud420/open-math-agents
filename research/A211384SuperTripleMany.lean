import A211384SuperTriplePrescribed

/-!
# Simultaneous earlier decreases indexed by intervals

Every t in the upper interval overlaps with every l in the lower
interval. For a fixed p and all sufficiently large r this yields
at least p/9 (rounded down) distinct earlier indices.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
variable {i j K : ℕ}

/-- Any two finite collections compatible with the row inequalities. -/
theorem grid_rows (hp : p.Prime) (B G : ℕ) (f g : Fin K → ℕ)
    (hs : ∀ i j, Rows p (f i) (g j)) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(2*p*r)) ≤ G*M (2*p*r) →
      (∀ j, B*Q 2 (g j*r) < Q 2 r) ∨
      (∀ i, B*Q 2 (f i*r) < Q 2 r ∨ B*Q 3 (3*(f i*r)) < Q 3 (f i*r)) := by
  have h : ∀ᶠ r : ℕ in atTop, ∀ i j, r.Prime → a (2*(2*p*r)) ≤ G*M (2*p*r) →
      LowRow r (f i) (g j) B :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => exact_rows hp (hs i j) B G
  filter_upwards [h] with r h hr ha
  by_cases hg : ∀ j, B*Q 2 (g j*r) < Q 2 r
  · exact .inl hg
  push Not at hg
  obtain ⟨j,hj⟩ := hg
  exact .inr fun i => (h i j hr ha).resolve_left hj.not_gt

def lowSlot (p i : ℕ) := (p+2)/3+i
def highSlot (p j : ℕ) := 2*p-1-j

theorem rows_slots (hi : i < p/9) (hj : j < p/9) :
    Rows p (lowSlot p i) (highSlot p j) := by
  unfold Rows lowSlot highSlot
  omega

/-- A quotient decrease with its larger index recorded explicitly. -/
def EarlierRow (r B z : ℕ) : Prop :=
  (∃ k, z=2*(k*r) ∧ 1<k ∧ B*Q 2 (k*r)<Q 2 r) ∨
  (∃ k, z=9*(k*r) ∧ 0<k ∧ B*Q 3 (3*(k*r))<Q 3 (k*r))

theorem many_rows (hp : p.Prime) (B G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(2*p*r)) ≤ G*M (2*p*r) →
      ∃ f : Fin (p/9) ↪ ℕ, ∀ i, f i < 2*(2*p*r) ∧ EarlierRow r B (f i) := by
  let l : Fin (p/9) → ℕ := fun i => lowSlot p i.val
  let t : Fin (p/9) → ℕ := fun i => highSlot p i.val
  have hs : ∀ i j, Rows p (l i) (t j) := fun i j => rows_slots i.isLt j.isLt
  filter_upwards [grid_rows hp B G l t hs] with r h hr ha
  rcases h hr ha with h|h
  · have hinj : Function.Injective (fun i => 2*(t i*r)) := by
      intro i j h
      have ht := Nat.eq_of_mul_eq_mul_right hr.pos
        (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h)
      unfold t highSlot at ht
      exact Fin.ext (by omega)
    refine ⟨⟨_,hinj⟩, fun i => ?_⟩
    change 2*(t i*r)<2*(2*p*r) ∧ EarlierRow r B (2*(t i*r))
    refine ⟨Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
      (hs i i).2.2.2 hr.pos) (by decide),.inl ⟨t i,rfl,?_,h i⟩⟩
    unfold t highSlot
    omega
  have hh (i : Fin (p/9)) :
      ∃ k, (k=2*l i ∨ k=9*l i) ∧ EarlierRow r B (k*r) := by
    have hl : 1 < l i := by unfold l lowSlot; omega
    rcases h i with h|h
    · exact ⟨2*l i,.inl rfl,.inl ⟨l i,mul_assoc ..,hl,h⟩⟩
    exact ⟨9*l i,.inr rfl,.inr ⟨l i,mul_assoc ..,by omega,h⟩⟩
  choose k hk hd using hh
  have hinj : Function.Injective fun i => k i*r := by
    intro i j h
    have ht := Nat.eq_of_mul_eq_mul_right hr.pos h
    have h₁ := hk i
    have h₂ := hk j
    unfold l lowSlot at h₁ h₂
    exact Fin.ext (by omega)
  refine ⟨⟨_,hinj⟩,fun i => ⟨?_,hd i⟩⟩
  change k i*r<2*(2*p*r)
  rw [←mul_assoc 2 (2*p)]
  have h₁ := (hs i i).2.1
  have h₂ := hk i
  exact Nat.mul_lt_mul_of_pos_right (by omega) hr.pos

theorem many_drop (hp : p.Prime) (B : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) →
      ∃ f : Fin (p/9) ↪ ℕ, ∀ i, f i < 2*(2*p*r) ∧ EarlierRow r B (f i) := by
  filter_upwards [many_rows hp B 4] with r h hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hp.two_le) hr.two_le
  exact h hr (two_m (by omega) hv hw)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.grid_rows
#print axioms SuperGrowth.Triple.many_rows
#print axioms SuperGrowth.Triple.many_drop
