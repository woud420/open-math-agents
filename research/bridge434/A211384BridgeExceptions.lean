import A211384BridgeLast
import A211384ShiftMargin

/-!
# Counting potentially vanishing discrepancies

For a fixed D and sufficiently large p with 0 < H ≤ p^(2D),
each vanishing discrepancy requires a prime q dividing p−1
with q^401 > p. There are at most 400 such primes, and at most
one of them contributes to the decomposition.
-/

namespace A211384Bridge
open Filter Finset A211384LowMass A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

def exceptional (p H : ℕ) :=
  (p^2-1).primeFactors.filter fun q => error p H ((p^2-1)/q) (anchor p q) = 0

theorem nonvanishing_sharp (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ H : ℕ, 0 < H → H ≤ p^(2*D) →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      ∀ q ∈ (p^2-1).primeFactors, q^401 ≤ p →
        0 < error p H ((p^2-1)/q) (anchor p q) := by
  filter_upwards [A211384Shift.sharp_growth D,eventually_ge_atTop 3]
    with p h hp3 hp H hH hH' ha hb q hq hq'
  obtain ⟨hq₀,hq₁,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨R,hR⟩ := term_dvd (Nat.div_dvd_of_dvd hq₁)
  rw [mul_comm] at hR
  by_contra! he
  have he' := Nat.eq_zero_of_le_zero he
  have h₀ := (zero_anchor hp hH hq hR hb he').1
  let c := anchor p q
  have hc : p-1 = q*c := by
    rw [show c = (p-1)/q by simp [c,anchor,h₀],Nat.mul_div_cancel' h₀]
  have hd : (p^2-1)/q = c*(p+1) := by
    apply Nat.eq_of_mul_eq_mul_left hq₀.pos
    rw [Nat.mul_div_cancel' hq₁,← mul_assoc,← hc,Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    have : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have hw := (zero_shape hp.pos hH (quot_pos hq) hR hb he').2.2
  rw [hd] at hw
  have hi := h q c H hq' hc ha hH'
  have hy := positive _ (show 0 < p-1 by omega)
  have hR' := Nat.pos_of_mul_pos_right (show 0 < R*a ((p^2-1)/q) by
    rw [← hR,hb]
    exact Nat.mul_pos hy (Nat.succ_pos _))
  have h₁ := Nat.le_mul_of_pos_left (a (c*(p+1))-a (c*p)) hR'
  have h₂ := A211384ABC.increasing (show p-1 < p by omega)
  have h₃ := Nat.le_mul_of_pos_left (a p) (pow_pos hp.pos D)
  change R*(a (c*(p+1))-a (c*p)) = a (p-1) at hw
  omega

theorem count_large {p : ℕ} {s : Finset ℕ} (hp : 1 < p)
    (hs : s ⊆ (p-1).primeFactors) (h : ∀ q ∈ s, p < q^401) :
    s.card ≤ 400 := by
  have hd : (∏ q ∈ s, q) ∣ p-1 := (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans
    (Nat.prod_primeFactors_dvd _)
  have hlt : ∏ q ∈ s, q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < p-1) hd)
    (by omega)
  have hh : p^s.card ≤ (∏ q ∈ s, q)^401 := by
    rw [← Finset.prod_pow]
    have hm := Finset.prod_le_prod (s:=s) (f:=fun _ => p) (g:=fun q => q^401)
      (fun q hq => (h q hq).le)
    simpa using hm
  have hi : p^s.card < p^401 := hh.trans_lt (Nat.pow_lt_pow_left hlt (by decide))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp).mp hi)

theorem exceptional_bound (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ H : ℕ, 0 < H → H ≤ p^(2*D) →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      (exceptional p H).card ≤ 400 ∧ (∀ q ∈ exceptional p H, q ∣ p-1 ∧ p < q^401) ∧
      ∀ k : ℕ, (zeros p H k).card ≤ 1 := by
  filter_upwards [nonvanishing_sharp D,eventually_ge_atTop 3] with p h hp3 hp H hH hH' ha hb
  have hi (q : ℕ) (hq : q ∈ exceptional p H) : q ∣ p-1 ∧ p < q^401 := by
    obtain ⟨hq',he⟩ := mem_filter.mp hq
    obtain ⟨R,hR⟩ := term_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq'))
    rw [mul_comm] at hR
    exact ⟨(zero_anchor hp hH hq' hR hb he).1,
      lt_of_not_ge (fun hv => (h hp H hH hH' ha hb q hq' hv).ne' he)⟩
  refine ⟨count_large hp.one_lt ?_ (fun q hq => (hi q hq).2),hi,at_most_one hp hp3 hH hb⟩
  intro q hq
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1,
    (hi q hq).1,by omega⟩

end A211384Bridge

#print axioms A211384Bridge.exceptional_bound
