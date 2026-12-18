import A211384Track21TripleLastEdges

/-!
# Removal of the last four binary witnesses
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


set_option exponentiation.threshold 5000
set_option maxHeartbeats 250000000

theorem last_contradiction {xs : List ℕ} (h : First 2 q (q^2))
    (ht : 1<t) (he : m*t=q*(q^2)-1) (ho : ¬2∣m)
    (hs : 1<x ∧ 5106783≤3*x ∧ 3*x≤t ∧ x≤u)
    (hj : a t≤a (3*x)+2^2101)
    (hz : 0<q^2 ∧ 2*q^2≤2500000) (hu : 0<u ∧ u≤5000000)
    (hy : 0<y ∧ y≤2*x)
    (hd : ∀ i∈xs, 0< i ∧ i≤5000000 ∧ i∣y)
    (hc : 0<readTerm u ∧ 2^55*table5 (2*q^2)*readTerm u<jointRead xs*table5 (q^2)) :
    False := by
  obtain ⟨hx,h₁,h₂,h₃⟩ := hs
  have h₄ := previous_large.trans (increasing.monotone h₁)
  have h₅ : a t≤2^55*a (3*x) := by omega
  have h₆ := h.transfer_power ht he (.inr ho)
  have hm := Nat.pos_of_mul_pos_right (by rw [he];have := Nat.mul_le_mul h.hq.two_le h.hz;omega : 0< m*t)
  have h₇ := Nat.le_mul_of_pos_left t hm
  have h₈ : 2*3*x<2*q*q^2 := by rw [mul_assoc,mul_assoc];omega
  have h₉ := mono_product h.prior (by decide : 0<2) hx (by decide : 0<3) (.inr (by decide)) h₈
  have h₁₀ := (Nat.mul_le_mul_right (a (3*x)) h₉).trans
    (by rw [←mult_eq]; exact increasing.monotone (Nat.mul_le_mul_left 2 h₂) : mult 2 (3*x)*a (3*x)≤a (2*t))
  have h₁₁ := h₁₀.trans_lt (by
    rw [mult_eq 2 t]
    exact Nat.mul_lt_mul_of_lt_of_le h₆.1 h₅ ((pos _ (by omega : 0<t)).trans_le h₅) :
    a (2*t)< mult 2 (q^2)*(2^55*a (3*x)))
  rw [←mul_assoc,mul_comm (mult 2 (q^2))] at h₁₁
  have h₁₂ := Nat.mul_le_mul_right (a (q^2)) (Nat.mul_le_mul_right (a x)
    (Nat.lt_of_mul_lt_mul_right h₁₁).le)
  rw [←mult_eq,mul_right_comm _ (a x),mul_assoc (2^55) _ (a (q^2)),←mult_eq] at h₁₂
  have hj' : 0<jointRead xs := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hc.2)
  rw [readTerm_eq hu.1 hu.2 hc.1.ne',table_eq _ (by omega) hz.2,table_eq _ hz.1 (by omega)] at hc
  exact hc.2.not_ge ((Nat.mul_le_mul_right _ ((Nat.le_of_dvd (pos _ hy.1)
    (jointRead_dvd hd hj')).trans (increasing.monotone hy.2))).trans (h₁₂.trans
      (Nat.mul_le_mul_left _ (increasing.monotone h₃))))

theorem First.binary_square_final (h : First 2 q (q^2)) : 1250000<q^2 := by
  by_contra! hu
  obtain ⟨e₁,e₂,e₃,e₄⟩ := last_edges
  rcases h.double_square_four hu with rfl|rfl|rfl|rfl
  · exact last_contradiction (m:=35) (u:=2508500) (y:=5000000) (xs:=[5000000]) h
      (by decide) (by decide) (by decide) (by decide) e₁ (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel)
  · exact last_contradiction (m:=107) (u:=1960818) (y:=3921500) (xs:=[3921500]) h
      (by decide) (by decide) (by decide) (by decide) e₂ (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel)
  · exact last_contradiction (m:=157) (u:=1702261) (y:=3404500) (xs:=[3404500]) h
      (by decide) (by decide) (by decide) (by decide) e₃ (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel)
  exact last_contradiction (m:=137) (u:=3212500) (y:=6279000)
    (xs:=[3139500,2093000,1255800,897000,273000,483000]) h
    (by decide) (by decide) (by decide) (by decide) e₄ (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.last_contradiction
#print axioms A211384Track20.First.binary_square_final
