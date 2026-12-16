import A211384SuperTripleBand

/-!
# Local alternatives at every sufficiently large triple drop
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

theorem loss_mono {b : ℕ} (hle : B≤b) (h : Loss x y b d) : Loss x y B d :=
  (Nat.mul_le_mul_right (Q x (y*d)) hle).trans_lt h

theorem short_or_reset {k : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : p<q)
    (hb : 0<B) (hc : 2≤C) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (p*q*r)=2 → 2 < Q 2 (p*q*r-1) →
      ∃ x y d, x.Prime ∧ y.Prime ∧ (x≠2 ∨ y≠2) ∧ x*y<6*p*q ∧
        r≤3*d ∧ k<d ∧ x*y*d<2*(p*q*r) ∧ Loss x y B d ∧
        (NearReset x y C d k ∨ ∀ t, t≤d → d≤t+k → Loss x y B t) := by
  have hc' : 0<C := by omega
  have h₀ : 0<B*(C^(6*p*q*k))^2 := by positivity
  filter_upwards [drop hp hq ho h₀, eventually_gt_atTop (3*k)] with r h hrr hr hr' hq'
  obtain ⟨x,y,d,hx,hy,ho',hd,hl,he⟩ := h hr hr' hq'
  have hd' : k<d := by omega
  have hi : x*y < 6*p*q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      _ < 2*(p*q*r) := hl
      _ ≤ 2*(p*q*(3*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
      _ = _ := by ring
  have hu : max x y≤6*p*q :=
    (max_le (Nat.le_mul_of_pos_right x hy.pos) (Nat.le_mul_of_pos_left y hx.pos)).trans hi.le
  have hj : Loss x y (B*(C^(max x y*k))^2) d :=
    loss_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right hc' (Nat.mul_le_mul_right k hu)) 2)) he
  refine ⟨x,y,d,hx,hy,ho',hi,hd,hd',hl,
    loss_mono (Nat.le_mul_of_pos_right B (by positivity)) hj,?_⟩
  by_cases hh : NearReset x y C d k
  · exact Or.inl hh
  exact Or.inr fun _ h₁ h₂ => band_loss hc hx.one_lt hy.one_lt (by omega) hj hh
    (by omega) h₁ h₂

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.short_or_reset
