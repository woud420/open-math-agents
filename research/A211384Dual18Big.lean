import A211384Dual18Div

/-!
# The first quotient two with all gains below seven and no earlier binary loss

Each deletion contains a prime exceeding the full initial table.
Consequently at least two such prime factors occur, counting multiplicity.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {u w z : ℕ}

theorem Bounded.contains (h : Bounded d) (hxd : x∣d) (hx : 2500000<x) :
    ∃ p : ℕ, p.Prime ∧ 2500000<p ∧ p∣x := by
  have hex : ∃ u, u∣x ∧ 59<u := ⟨x,dvd_rfl,by omega⟩
  let u := Nat.find hex
  obtain ⟨hu,hu'⟩ : u∣x ∧ 59<u := Nat.find_spec hex
  have h₀ : 2500000<u := lt_of_not_ge (fun hl => hu'.not_ge (h.gap (hu.trans hxd) hl))
  by_cases hp : u.Prime
  · exact ⟨u,hp,h₀,hu⟩
  obtain ⟨p,⟨q,hpq⟩,hp₀,hp₁⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤u)).mp hp
  have h₁ : 0<q := Nat.pos_of_mul_pos_left (show 0<p*q by omega)
  have h₂ : q<u := by rw [hpq];simpa using Nat.mul_lt_mul_of_pos_right hp₀ h₁
  have h₃ : p≤59 := le_of_not_gt fun ht => Nat.find_min hex hp₁
    ⟨(show p∣u from ⟨q,hpq⟩).trans hu,ht⟩
  have h₄ : q≤59 := le_of_not_gt fun ht => Nat.find_min hex h₂
    ⟨(show q∣u by rw [hpq];exact dvd_mul_left ..).trans hu,ht⟩
  have := Nat.mul_le_mul h₃ h₄
  omega

theorem Bounded.double_large (h : Bounded d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2500000<p ∧ 2500000<q ∧ p*q∣d ∧
      mult 2 p≤18 ∧ mult 2 q≤18 := by
  have hd := h.prior.start
  have hm := Nat.minFac_prime (show d≠1 by omega)
  have ht := (h.rows d.minFac (Nat.mem_primeFactors.mpr ⟨hm,Nat.minFac_dvd _,by omega⟩)).1
  obtain ⟨p,hp,hp₀,hp₁⟩ := h.contains (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) ht
  have hp₂ := hp₁.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd _))
  have hu := (h.rows p (Nat.mem_primeFactors.mpr ⟨hp,hp₂,by omega⟩)).1
  obtain ⟨q,hq,hq₀,hq₁⟩ := h.contains (Nat.div_dvd_of_dvd hp₂) hu
  have hpq := (Nat.dvd_div_iff_mul_dvd hp₂).mp hq₁
  have hq₂ := hq₁.trans (Nat.div_dvd_of_dvd hp₂)
  have h₀ := Nat.le_of_dvd (show 0<d by omega) hpq
  have h₁ := Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have h₂ := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  exact ⟨p,q,hp,hq,hp₀,hq₀,hpq,h.upper hp.one_lt hp₂ (by omega),h.upper hq.one_lt hq₂ (by omega)⟩

theorem Bounded.size (h : Bounded d) : 6250005000000<d := by
  obtain ⟨p,q,_,_,hp,hq,hpq,_⟩ := h.double_large
  have hl := Nat.mul_le_mul (show 2500001≤p by omega) (show 2500001≤q by omega)
  have := Nat.le_of_dvd (show 0<d by have := h.prior.start;omega) hpq
  omega

end A211384Dual18
#print axioms A211384Dual18.Bounded.double_large
#print axioms A211384Dual18.Bounded.size
