import A211384Jump17Joint

/-!
# Earlier odd losses dividing the predecessor of a solitary binary loss
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

private theorem seed_8 (hn : 8≤n) (hu : n<155) : 4≤ mult 2 n ∧ (¬2∣n → 6≤ mult 2 n) := by
  unfold mult
  rw [←table_eq (2*n) (by omega) (by omega),←table_eq n (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 155, 8≤ i.val →
    4≤table5 (2*i.val)/table5 i.val ∧ (¬2∣i.val → 6≤table5 (2*i.val)/table5 i.val))
      ⟨n,hu⟩ hn

theorem before_low (hl : FirstLow d) (hn : 8≤n) (hu : n<d) : 4≤ mult 2 n := by
  by_cases hh : n<155
  · exact (seed_8 hn hh).1
  exact hl.2.2 _ (by omega) hu

def OddDivisorLoss (d : ℕ) : Prop :=
  ∃ u : ℕ, u∣d-1 ∧ 2500000<u ∧ ¬2∣u ∧ ¬u.Prime ∧
    (mult 2 u=4 ∨ mult 2 u=5) ∧
    (∀ t, t∣u → 8≤t → t<u → 6≤ mult 2 t) ∧
    ∃ p, p ∈ u.primeFactors ∧ 8≤u/p ∧ mult 2 u< mult 2 (u/p)

theorem earlier_odd (hl : FirstLow d) (hb : IsolatedBinary d) : OddDivisorLoss d := by
  have hd := hl.large
  obtain ⟨q,_,_,hw,h⟩ := hb
  have ho : ¬2∣d-1 := by rcases h with h|h <;> omega
  have hex : ∃ x, x∣d-1 ∧ 8≤x ∧ mult 2 x<6 := ⟨d-1,dvd_rfl,by omega,by omega⟩
  let u := Nat.find hex
  have hu : u∣d-1 ∧ 8≤u ∧ mult 2 u<6 := Nat.find_spec hex
  have hu' := Nat.le_of_dvd (show 0<d-1 by omega) hu.1
  have ho' : ¬2∣u := fun h => ho (h.trans hu.1)
  have h₀ := before_low hl hu.2.1 (by omega)
  have h₁ : 155≤u := by
    by_contra! hh
    exact hu.2.2.not_ge ((seed_8 hu.2.1 hh).2 ho')
  have h₂ : 2500000<u := by
    by_contra! hh
    have hg := initial_forty h₁ hh
    have hx := Nat.mul_le_mul_right (a u) hu.2.2
    rw [Nat.succ_mul,←mult_eq] at hx
    omega
  have hp : ¬u.Prime := by
    intro hp
    have := prime_multiple hp (by omega)
    omega
  have h₃ : ∀ t, t∣u → 8≤t → t<u → 6≤ mult 2 t := by
    intro t ht ht' htu
    exact le_of_not_gt (fun hh => Nat.find_min hex htu ⟨ht.trans hu.1,ht',hh⟩)
  have h₄ := Nat.minFac_sq_le_self (show 0<u by omega) hp
  have h₅ := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have h₆ : u.minFac≤u/u.minFac :=
    (Nat.le_div_iff_mul_le (Nat.minFac_prime (by omega : u≠1)).pos).mpr (by rw [←sq];exact h₄)
  have h₇ : 8≤u/u.minFac := by
    by_contra! h'
    have := Nat.mul_le_mul (h₆.trans h'.le) h'.le
    omega
  have hm : u.minFac ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
  refine ⟨u,hu.1,h₂,ho',hp,by omega,h₃,u.minFac,hm,h₇,?_⟩
  exact hu.2.2.trans_le (h₃ _ (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) h₇
    (Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt))

end A211384Jump17
#print axioms A211384Jump17.before_low
#print axioms A211384Jump17.earlier_odd
