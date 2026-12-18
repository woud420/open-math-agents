import A211384Bit19PairRows

/-!
# A divisor of four bounds the entire loss after pairwise cancellation
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem covered (hp : p∈d.primeFactors) :
    M d ∣ a (2*(d/p))*across d p := by
  have hd := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  apply A211384Drop.from_cofactors hd
  intro q hq
  exact (lift_iff (pos _ (row_pos hq))).mpr ((shared_dvd hp hq).trans (dvd_lcm hq))

theorem retained (hp : p∈d.primeFactors) (ht : a (2*d) ∣ t*M d) :
    ∃ c : ℕ, 0<c ∧ c∣t ∧ mult p (2*(d/p))=c*across d p := by
  have hx := Nat.mul_pos (by decide : 0<2) (row_pos hp)
  have hu := (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower hx p)
  have he := (shared_upper d p).trans (Nat.gcd_dvd_right ..)
  have hh := ht.trans (Nat.mul_dvd_mul_left t (covered hp))
  rw [←at_row hp (by decide : 0<2),mul_comm _ (a _),mul_left_comm t] at hh
  have hl := Nat.dvd_of_mul_dvd_mul_left (pos _ hx) hh
  obtain ⟨c,hc⟩ := he
  have hs := Nat.pos_of_mul_pos_right (hu.trans_eq hc)
  refine ⟨c,Nat.pos_of_mul_pos_left (hu.trans_eq hc),?_,hc.trans (mul_comm ..)⟩
  rw [hc,mul_comm t] at hl
  exact Nat.dvd_of_mul_dvd_mul_left hs hl

theorem retained_drop (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) :
    mult p (2*(d/p))=across d p ∨ mult p (2*(d/p))=2*across d p ∨
      mult p (2*(d/p))=4*across d p := by
  have ht : a (2*d) ∣ 4*M d := by
    rw [mult_eq,hv]
    rcases (drop_two hd hv hw).2.1 with h|h
    · rw [h];exact ⟨2,by ring⟩
    rw [h];exact dvd_of_eq (by ring)
  obtain ⟨c,hpos,hc,he⟩ := retained hp ht
  have hcf : c=1 ∨ c=2 ∨ c=4 := by
    have hc₄ := Nat.le_of_dvd (by decide : 0<4) hc
    interval_cases c <;> first | decide | contradiction
  rw [he]
  rcases hcf with h|h|h <;> simp [h]

theorem retained_strict (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (hh : 3≤p) :
    1<across d p := by
  have h₀ := low_double (by omega) hv
  have h₁ := Nat.mul_le_mul_right (d/p) hh
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at h₁
  have h₂ := A211384AP19.six (show 155≤ max 155 (2*(d/p)) by omega)
    (show 12*max 155 (2*(d/p))≤5*(2*d) by omega)
  have h₃ := increasing.monotone (show 2*(d/p)≤ max 155 (2*(d/p)) by omega)
  have h₄ := Nat.lt_of_mul_lt_mul_right (show 6*a (2*(d/p))< mult p (2*(d/p))*a (2*(d/p)) by
    rw [at_row hp (by decide : 0<2)]
    omega)
  rcases retained_drop hd hv hw hp with h|h|h <;> omega

end A211384Bit19
#print axioms A211384Bit19.covered
#print axioms A211384Bit19.retained
#print axioms A211384Bit19.retained_drop
#print axioms A211384Bit19.retained_strict
