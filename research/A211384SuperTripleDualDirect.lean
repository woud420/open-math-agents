import A211384SuperTripleDualBands

/-!
# Earlier decreases at the original base

If the ratio q/p stays strictly between one and two, losses at
multiples of d are unnecessary. One entire interval of multipliers
works at d. The fixed scale is either p or q.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q d u v l D B C : ℕ}

theorem cost (hp : 0 < p) (hd : 0 < d) (hu : u ≤ 2*q)
    (h : a (2*(p*q*d))*a d ≤ C*(a (p*d)*a (q*d)))
    (he : ¬Loss p u B d) : a (u*d) ≤ B*C*a (q*d) := by
  have hv := row_comparison (le_of_not_gt he : Q p d ≤ B*Q p (u*d))
  have hh : p*u*d ≤ 2*(p*q*d) := by
    rw [←mul_assoc 2 _ d, ←mul_assoc 2 p,mul_comm 2 p,mul_assoc p 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
  apply Nat.le_of_mul_le_mul_left _ (apos (Nat.mul_pos hp hd))
  calc
    _ ≤ B*a (p*u*d)*a d := hv
    _ ≤ B*(a (2*(p*q*d))*a d) := by
      rw [←mul_assoc];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone hh))
    _ ≤ B*(C*(a (p*d)*a (q*d))) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

def Above (D p x : ℕ) : Prop :=
  (4*D-1)*p ≤ (2*D)*x ∧ 4*D*x ≤ (8*D-1)*p

def Direct (D p q d B : ℕ) : Prop := ∀ u, Above D q u → Loss p u B d

theorem above_bounds (hD : 0 < D) (hp : 0 < p) (hu : Above D p u) :
    p < u ∧ u < 2*p := by
  obtain ⟨hl,hr⟩ := hu
  constructor
  · by_contra! hh
    have h₀ := Nat.mul_lt_mul_of_pos_right (show 2*D < 4*D-1 by omega) hp
    exact h₀.not_ge (hl.trans (Nat.mul_le_mul_left _ hh))
  by_contra! hh
  have h₀ := Nat.mul_lt_mul_of_pos_right (show 8*D-1 < 8*D by omega) hp
  nlinarith only [h₀,hr,Nat.mul_le_mul_left (4*D) hh]

theorem direct (hD : 0 < D) (B C : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ p q d : ℕ, s = p*d → 0<d →
      (D+1)*p ≤ D*q → D*q ≤ (2*D-1)*p →
      a (2*(p*q*d))*a d ≤ C*(a (p*d)*a (q*d)) →
      Direct D p q d B ∨ Direct D q p d B := by
  filter_upwards [above_two ((B*C)^2) (4*D+1) (2*D) (by omega) (by omega),
    eventually_gt_atTop 0] with s h hg p q d hs hd h₁ h₂ hh
  subst s
  have hp := Nat.pos_of_mul_pos_right hg
  have hq := Nat.pos_of_mul_pos_left ((Nat.mul_pos (show 0<D+1 by omega) hp).trans_le h₁)
  by_contra! he
  unfold Direct at he
  push Not at he
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := he
  have ha := cost hp hd (above_bounds hD hq hu).2.le hh hu'
  rw [mul_comm p q,mul_comm (a (p*d))] at hh
  have hb := cost hq hd (above_bounds hD hp hv).2.le hh hv'
  have ht : q ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by omega)
    calc
      _ ≤ 2*((2*D-1)*p) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ h₂
      _ ≤ (4*D-1)*p := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := hv.1
  have hs : (4*D+1)*p ≤ 2*D*u := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      _ ≤ (4*D-1)*((D+1)*p) := by
        rw [←mul_assoc, ←mul_assoc]
        apply Nat.mul_le_mul_right
        nlinarith only [hD,Nat.mul_le_mul_right (D+1)
          (show 4*D ≤ 4*D-1+1 by omega)]
      _ ≤ _ := (Nat.mul_le_mul_left _ h₁).trans
        (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hu.1)
  have hk := h (u*d) (by rw [←mul_assoc, ←mul_assoc (2*D)];exact Nat.mul_le_mul_right _ hs)
  rw [sq,mul_assoc (B*C)] at hk
  exact hk.not_ge (ha.trans (Nat.mul_le_mul_left _
    ((increasing.monotone (Nat.mul_le_mul_right d ht)).trans hb)))

theorem direct_drop (hD : 0 < D) (B : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ p q d : ℕ, s = p*d → p.Prime → q.Prime → 0 < d →
      (D+1)*p ≤ D*q → D*q ≤ (2*D-1)*p →
      (∀ t, Nat.Prime t → t ∣ p*q*d → t=p ∨ t=q) →
      Q 2 (p*q*d) = 2 → 2 < Q 2 (p*q*d-1) →
      Direct D p q d B ∨ Direct D q p d B := by
  filter_upwards [direct hD B 4] with s h p q d he hp hq hd h₁ h₂ hs hv hw
  exact h p q d he hd h₁ h₂ (two_prime_cost hp hq hd hs hv hw)

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.direct
#print axioms SuperGrowth.Triple.Dual.direct_drop
