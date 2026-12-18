import A211384Track21TripleAllPowers

/-!
# A small set of possible odd mixed powers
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
set_option maxHeartbeats 200000000

abbrev matchBlock (q z i k t p : ℕ) : Prop :=
  let y := (p*z-1)/(k*t)+1
  p*z≤y*(k*t) ∧ i*y*(k*t)<q*p*z

theorem power_block (hi : 0< i) (ho : ¬2∣i) (ht : 1<k*t) (ha : q*z≤ i*t)
    (hs : (k=4 ∧ 2500000≤ i*t ∧ B=1100) ∨ (k=4 ∧ 13650000≤ i*t ∧ B=1340) ∨
      (k=3 ∧ 19470000≤ i*t ∧ B=800))
    (hu : k*t≤5000000 ∧ z≤2500000 ∧ q≤200)
    (hc : 0<readTerm (k*t) ∧ readTerm (k*t)≤2^B*table5 z)
    (hid : ∀ p : Fin (q+1), 7≤p.val → A211384GreedyTable.prime p.val=true →
      (H≤1 → (p.val=19 ↔ H=1)) → matchBlock q z i k t p.val)
    (h : First p q z) (hp : 7≤p) (hq : p≤q) (he : H≤1 → (p=19 ↔ H=1)) : False := by
  let y := (p*z-1)/(k*t)+1
  have hy : 0<y := Nat.succ_pos _
  have hq' := hu.2.2
  obtain ⟨hb,hd⟩ := hid ⟨p,by omega⟩ hp ((A211384GreedyTable.prime_iff (by omega)).mpr h.hp) he
  change p*z≤y*(k*t) at hb
  change i*y*(k*t)<q*p*z at hd
  have h₁ := (h.swap.dilate ht hi hy (.inl ho) hd ha hb rfl).1
  have h₂ : k*(i*t)<q*p*z := by
    apply lt_of_le_of_lt _ hd
    rw [show i*y*(k*t)=y*(k*(i*t)) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ : 2^B≤ mult k (i*t) := by
    rcases hs with ⟨rfl,hm,rfl⟩|⟨rfl,hm,rfl⟩|⟨rfl,hm,rfl⟩
    · exact (far_q4 h.swap.prior h₂ hm).le
    · exact (large_four h.swap.prior h₂.le hm).le
    exact (boosted_late h.swap.prior h₂.le hm).le
  have hz := h.hz
  rw [readTerm_eq (by omega) hu.1 hc.1.ne',table_eq z (by omega) hu.2.1] at hc
  exact h₁.not_ge (hc.2.trans (Nat.mul_le_mul_right _ h₃))

end A211384Track20
#print axioms A211384Track20.power_block
