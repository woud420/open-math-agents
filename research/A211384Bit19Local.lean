import A211384Bit19Gains
import A211384GreedyConclusion

/-!
# Cancellation in the recovered quotients for any jump
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem local_bound (h : Four) (hd : 7≤d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (ho : p<q) (hk : 0<k) (hw : mult k d=C) (ha : a d=B*M d) (i j : ℕ) :
    let X := AnyJump.lowerTerms p (d/p) k C B i
    let Y := AnyJump.lowerTerms q (d/q) k C B j
    q^49*(X*mult 2 (d/q))^20 ≤ (2*p)^49*(Y*mult 2 (d/p))^20 ∧
    q^12*(X*mult 2 (d/q))^5 ≤ (2*p)^12*(Y*mult 2 (d/p))^5 ∧
    ((∃ u, 0<u ∧ 4^u*p≤q ∧ Y*mult 2 (d/p)≤28^u*(X*mult 2 (d/q))) ↔
      d=39 ∧ p=3 ∧ q=13) := by
  have hB := Nat.pos_of_mul_pos_right (show 0<B*M d by rw [←ha]; exact pos _ (by omega))
  have he := stronger h hp hq ho
  have hf := first_never h hp hq ho
  have hg : (∃ u, 0<u ∧ 4^u*p≤q ∧
      mult q (d/q)*mult 2 (d/p)≤28^u*(mult p (d/p)*mult 2 (d/q))) ↔ d=39 ∧ p=3 ∧ q=13 :=
    ⟨fun hx => (classify h hp hq ho).mp (.inr hx),
      fun hx => ((classify h hp hq ho).mpr hx).resolve_left (not_lt_of_ge hf)⟩
  dsimp only at he hf ⊢
  rw [row_exact hd hp hk ha hw i,row_exact hd hq hk ha hw j,mul_assoc B,mul_assoc B] at he hf
  constructor
  · rw [mul_pow B,mul_pow B,mul_left_comm _ (B^20),mul_left_comm ((2*p)^49)] at he
    exact Nat.le_of_mul_le_mul_left he (by positivity)
  constructor
  · rw [mul_pow B,mul_pow B,mul_left_comm _ (B^5),mul_left_comm ((2*p)^12)] at hf
    exact Nat.le_of_mul_le_mul_left hf (by positivity)
  rw [←hg]
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [row_exact hd hp hk ha hw i,row_exact hd hq hk ha hw j,mul_assoc B,mul_assoc B,
    mul_left_comm (28^u) B]
  exact (Nat.mul_le_mul_left_iff hB).symm

end A211384Bit19
#print axioms A211384Bit19.local_bound
