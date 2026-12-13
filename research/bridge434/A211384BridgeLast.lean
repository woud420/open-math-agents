import A211384BridgeShift

/-!
# Only the final active prime divisor can have zero discrepancy

All active discrepancies are nonzero if the terminal multiplier
contributes. If one vanishes, it is the largest active slot.
-/

namespace A211384Bridge
open Filter Finset A211384LowMass A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2000

def zeros (p H k : ℕ) :=
  (active (p^2-1) (a p * a (p-1)) k).filter fun q =>
    error p H ((p^2-1)/q) (anchor p q) = 0

theorem zero_is_last {p H q k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hH : 0 < H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) (hq : q ∈ zeros p H k) :
    let N := p^2-1
    let S := a p*a (p-1)
    q ∣ p-1 ∧ terminal N S k = 1 ∧ ∀ j ∈ active N S k, j ≤ q := by
  intro N S
  obtain ⟨ha,he⟩ := mem_filter.mp hq
  have hq' := (mem_filter.mp ha).1
  obtain ⟨R,hR⟩ := term_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq'))
  rw [mul_comm] at hR
  obtain ⟨_,ht,hi⟩ := zero_support (k:=k) hp hp3 hq' hR hb he
  exact ⟨(zero_anchor hp hH hq' hR hb he).1,
    by rw [terminal,ht,Nat.gcd_one_right],hi⟩

theorem at_most_one {p H : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hH : 0 < H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) (k : ℕ) :
    (zeros p H k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq j hj
  have hg := (zero_is_last hp hp3 hH hb hq).2.2
  have hf := (zero_is_last hp hp3 hH hb hj).2.2
  exact le_antisymm (hf q (mem_filter.mp hq).1) (hg j (mem_filter.mp hj).1)

theorem last_alternative :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let N := p^2-1
      let S := a p*a (p-1)
      let I := active N S 6
      ∃ H : ℕ, 1 < H ∧ a N = a (p-1)*(a p*H+1) ∧
        let m := mass (a (p-1)*H+1) S 6
        a (p^2) < (m * (terminal N S 6 * ∏ q ∈ I, cost p H q)) ^ 100 ∨
          ∃ q ∈ I, q ∣ p-1 ∧ terminal N S 6 = 1 ∧ (∀ j ∈ I, j ≤ q) ∧
            error p H (N/q) (anchor p q) = 0 ∧
            a (p^2) < (m * (exactPart N S 6 q * ∏ j ∈ I.erase q, cost p H j)) ^ 100 := by
  filter_upwards [eventual_mass,eventually_ge_atTop 3] with p hh hp3 hp hu N S I
  obtain ⟨H,hH,ha,hb⟩ := A211384ABC.split_square hp hp3 hu
  obtain ⟨hs,h₀⟩ := hh hp hu
  have hH' : 1 < H := by
    by_contra! h
    rw [show H=1 by omega,mul_one,← OMA.A211384.prime_increment _ hp3 hp,← sq] at ha
    exact hs.ne ha.symm
  refine ⟨H,hH',hb,?_⟩
  intro m
  rw [exact_maximal hp hp3 ha hu] at h₀
  change a (p^2) < (m * (terminal N S 6 * ∏ q ∈ N.primeFactors, exactPart N S 6 q)) ^ 100 at h₀
  rw [active_prod] at h₀
  have bound (j : ℕ) (hj : j ∈ I) (hne : j ∉ zeros p H 6) : exactPart N S 6 j ≤ cost p H j := by
    have hz : error p H ((p^2-1)/j) (anchor p j) ≠ 0 := fun he => hne (mem_filter.mpr ⟨hj,he⟩)
    have h := charge_bound (k:=6) hp hp3 hb (mem_filter.mp hj).1
    simpa only [charge,limit,ite_eq_right hz,cost] using h
  by_cases h : (zeros p H 6).Nonempty
  · obtain ⟨q,hq⟩ := h
    obtain ⟨hd,ht,hi⟩ := zero_is_last hp hp3 hH hb hq
    obtain ⟨hI,he⟩ := mem_filter.mp hq
    refine Or.inr ⟨q,hI,hd,ht,hi,he,?_⟩
    rw [ht,one_mul,← Finset.mul_prod_erase I (exactPart N S 6) hI] at h₀
    apply h₀.trans_le
    apply Nat.pow_le_pow_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Finset.prod_le_prod
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact bound j hj' (fun hz => hne ((card_le_one.mp (at_most_one hp hp3 hH hb 6)) j hz q hq))
  left
  apply h₀.trans_le
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Finset.prod_le_prod (fun j hj => bound j hj (fun hz => h ⟨j,hz⟩))

end A211384Bridge

#print axioms A211384Bridge.last_alternative
