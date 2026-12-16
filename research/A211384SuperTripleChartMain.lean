import A211384SuperTripleChartRows

/-!
# A decrease at a prime pair at most seven for each listed triple
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Chart

theorem conflict {c : Sheet} (hv : valid p q c) (hr : 0<r) (hb : 0<B)
    (ht : 0<t) (ht' : t≤r) (ha : Bound t B (2*(p*q*r)) p q r 1 C)
    (hg : Growth (2*(p*q*r)) r t B C)
    (hn : ∀ u∈c.rows, Q u.s (u.k*r) ≤ B * Q u.s (u.u*(u.k*r))) : False := by
  have h := compare (r:=r) (t:=t) hb hv
  obtain ⟨hp,hq,hg₀,hg₁,hs,_⟩ := hv
  have h₁ := rows_bound ht ht' hb hs hn
  have h₂ := rows_positive (t:=t) hr hb hs
  have h₃ := hg c.gap (2*c.gap+1) hg₀ (by omega) (by
    rw [←mul_assoc 2 (p*q)]
    exact Nat.mul_lt_mul_of_pos_right hg₁ hr)
  have h₄ := Nat.mul_pos (wpos (t:=t) hb (Nat.mul_pos hp hr))
    (wpos (t:=t) hb (Nat.mul_pos hq hr))
  unfold Bound at ha
  rw [one_mul] at ha
  have h₅ := Nat.pow_le_pow_left ha 2
  have h₆ := Nat.mul_le_mul_left (W t B (c.gap*r)) (Nat.mul_le_mul h₅ h₁)
  have h₇ := Nat.mul_lt_mul_of_pos_right h₃ (Nat.mul_pos (Nat.pow_pos h₄ (n:=2)) h₂)
  rw [mul_pow] at h₆
  unfold front back at h
  simp only [total,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    List.map_nil,List.prod_nil,mul_one,one_mul,mul_assoc 2 (p*q) r] at h
  unfold total at h₆ h₇
  have h₈ : False := by
    apply h₇.not_ge
    calc
      _ = _ := ?_
      _ ≤ _ := h
      _ = _ := ?_
      _ ≤ _ := h₆
      _ = _ := ?_
    all_goals ring
  exact h₈

end Chart

theorem charts (h : Listed p q) (hr : 0<r) (hb : 0<B)
    (ht : 0<t) (ht' : t≤r) (ha : Bound t B (2*(p*q*r)) p q r 1 C)
    (hg : Growth (2*(p*q*r)) r t B C) :
    ∃ x y d, x.Prime ∧ y.Prime ∧ (x≠2 ∨ y≠2) ∧ x≤7 ∧ y≤7 ∧ r∣d ∧ r≤d ∧
      x*y*d<2*(p*q*r) ∧ B*Q x (y*d)<Q x d := by
  by_contra he
  have hv := Chart.check h
  apply Chart.conflict hv hr hb ht ht' ha hg
  intro u hu
  obtain ⟨hs,hu,ho,hs',hu',hk,hl⟩ := hv.2.2.2.2.1 u hu
  apply le_of_not_gt
  intro hh
  refine he ⟨u.s,u.u,u.k*r,hs,hu,ho,hs',hu',dvd_mul_left ..,
    Nat.le_mul_of_pos_left _ hk,?_,hh⟩
  rw [←mul_assoc (u.s*u.u) u.k,←mul_assoc 2 (p*q)]
  exact Nat.mul_lt_mul_of_pos_right hl hr

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.charts
