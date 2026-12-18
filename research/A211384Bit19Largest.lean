import A211384Bit19Retained

/-!
# How much a single distinct pair must retain
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem shared_pos (hp : p∈d.primeFactors) (q : ℕ) : 0< shared d p q :=
  Nat.gcd_pos_of_pos_left _ (missing_pos _
    ((Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (row_pos hp) p)))

theorem without_self (hp : p∈d.primeFactors) :
    across d p ∣ ∏ q∈d.primeFactors.erase p, shared d p q := by
  apply Finset.lcm_dvd
  intro q hq
  by_cases h : q=p
  · subst q
    have hx := (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (row_pos hp) p)
    apply dvd_trans (b:=1) _ (one_dvd _)
    exact (Nat.gcd_dvd_left ..).trans (by rw [missing,Nat.gcd_self,Nat.div_self hx])
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h,hq⟩)

theorem largest (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (hh : 3≤p) :
    ∃ q∈d.primeFactors, q≠p ∧ 1< shared d p q ∧
      mult p (2*(d/p))≤4*shared d p q^(d.primeFactors.card-1) ∧
      Nat.Coprime (shared d p q) (shared d q p) := by
  obtain ⟨s,r,i,h⟩ := transfer hd hv hw hp
  have hn : (d.primeFactors.erase p).Nonempty := ⟨s,mem_erase.mpr ⟨h.different.symm,h.finish⟩⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image _ (shared d p) hn
  have hl : across d p≤ shared d p q^(d.primeFactors.card-1) := by
    rw [←card_erase_of_mem hp]
    exact (Nat.le_of_dvd (prod_pos (fun u _ => shared_pos hp u)) (without_self hp)).trans
      (prod_le_pow_card _ _ _ hmax)
  have ht := (retained_strict hd hv hw hp hh).trans_le hl
  have h₁ : 1< shared d p q := by
    by_contra! he
    have := Nat.pow_le_pow_left he (d.primeFactors.card-1)
    rw [one_pow] at this
    omega
  have h₂ := (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (row_pos hp) p)
  refine ⟨q,(mem_erase.mp hq).2,(mem_erase.mp hq).1,h₁,?_,?_⟩
  · rcases retained_drop hd hv hw hp with hh|hh|hh <;> omega
  exact Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left ..)
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left ..) (missing_coprime h₂ _))

end A211384Bit19
#print axioms A211384Bit19.without_self
#print axioms A211384Bit19.largest
