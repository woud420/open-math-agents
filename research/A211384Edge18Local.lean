import A211384Edge18RatioPair
import A211384GreedyConclusion

/-!
# The relative test produces a bad step below the larger doubled cofactor
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem local_descent (hd : 7≤d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) (hs : 300≤d/q ∨ 8000≤d/p)
    (ha : a d=B*M d) (hk : 0<k) (hw : mult k d=C) (i j : ℕ)
    (hb : let X := AnyJump.lowerTerms p (d/p) k C B i
          let Y := AnyJump.lowerTerms q (d/q) k C B j
          (2*p)^12*(Y*mult 2 (d/p))^5 < q^12*(X*mult 2 (d/q))^5) :
    Earlier (2*(d/p)) := by
  have hx := row_pos hp
  have hy := row_pos hq
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  rw [row_exact hd hp hk ha hw i,row_exact hd hq hk ha hw j,mul_assoc,mul_assoc] at hh
  have hB : 0<B := Nat.pos_of_mul_pos_right (show 0<B*M d by rw [←ha];exact pos _ (by omega))
  by_contra he
  exact hb.not_ge (ratio_double hx hy (Nat.div_le_div_left ho.le
    (Nat.prime_of_mem_primeFactors hp).pos) le_rfl hs he (h₀.trans h₁.symm)
    (Nat.eq_of_mul_eq_mul_left hB hh))

theorem local_bad (hd : 2500000<d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) (hk : 0<k) (hw : mult k d=C)
    (ha : a d=B*M d) (i j : ℕ)
    (hb : let X := AnyJump.lowerTerms p (d/p) k C B i
          let Y := AnyJump.lowerTerms q (d/q) k C B j
          (2*p)^12*(Y*mult 2 (d/p))^5 < q^12*(X*mult 2 (d/q))^5) :
    ∃ n, 5000000<n ∧ n<2*(d/p) ∧ n<d ∧ Bad n := by
  obtain ⟨n,hn,hn'⟩ := local_descent (by omega : 7≤d) hp hq ho
    (pair_size hd hp hq ho) ha hk hw i j hb
  have h₀ := Nat.mul_le_mul_right (d/p) (Nat.prime_of_mem_primeFactors hp).two_le
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at h₀
  exact ⟨n,lt_of_not_ge (fun h => bounded n h hn'),hn,hn.trans_le h₀,hn'⟩
theorem minimal_pair (h : A211384GreedyTable.Fifth.Minimal d)
    (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ho : p<q)
    (hk : 0<k) (hw : mult k d=C) (ha : a d=B*M d) (i j : ℕ) :
    let X := AnyJump.lowerTerms p (d/p) k C B i
    let Y := AnyJump.lowerTerms q (d/q) k C B j
    q^12*(X*mult 2 (d/q))^5 ≤ (2*p)^12*(Y*mult 2 (d/p))^5 := by
  have hd := h.large
  apply le_of_not_gt
  intro hb
  obtain ⟨n,_,_,hn,hn'⟩ := local_bad (by omega : 2500000<d) hp hq ho hk hw ha i j hb
  exact h.first ⟨n,hn,hn'⟩

end A211384Edge18
#print axioms A211384Edge18.local_descent
#print axioms A211384Edge18.local_bad
#print axioms A211384Edge18.minimal_pair
