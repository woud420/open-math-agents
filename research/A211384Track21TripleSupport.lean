import A211384Track21TripleCover

/-!
# Arithmetic restrictions on the prime divisors of a composite base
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


variable {s : ℕ}

theorem erase_two (hq : q.Prime) (hr : r.Prime) (hs : s ∈ (q*(r*x)).primeFactors)
    (hsq : s≠q) (hsr : s≠r) : s ∈ x.primeFactors := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hs
  have hd' := (hp.dvd_mul.mp hd).resolve_left
    (fun hh => hsq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hh))
  exact Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp hd').resolve_left
    (fun hh => hsr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hh)),by rintro rfl;simp at hn⟩

theorem First.triple_extra (h : First p q (r*x)) (hq : 3≤q) (hr : r.Prime)
    (hl : 5007974400≤p*(r*x)) (ha : 3*(r*x)≤t) (hb : t≤5000000)
    (hh : m*t=q*(r*x)-1) (ho : ¬2∣p ∨ ¬2∣m) :
    ∃ s ∈ x.primeFactors, s≠q ∧ s≠r ∧
    (s<q*r ∨ ∃ u ∈ x.primeFactors, u≠q ∧ u≠r ∧ u≠s) := by
  obtain ⟨s,hs,hq',hr'⟩ := h.triple_third hq hr hl ha hb hh ho
  have hx := Nat.pos_of_mul_pos_left (lt_trans Nat.zero_lt_one h.hz)
  have hs' := erase_two h.hq hr hs hq' hr'
  refine ⟨s,hs',hq',hr',?_⟩
  by_contra! hf
  obtain ⟨hle,hf⟩ := hf
  have hsx := Nat.dvd_of_mem_primeFactors hs
  have hs₀ := (Nat.prime_of_mem_primeFactors hs).pos
  have hu := Nat.mul_pos h.hq.pos (Nat.mul_pos hr.pos hx)
  have hj : 0<q*(r*x)/s := Nat.div_pos (Nat.le_of_dvd hu hsx) hs₀
  have hk := h.triple_cover hq hr hl ha hb hh ho (pos _ hj)
    (by intro v hv hvq hvr
        rw [hf v (erase_two h.hq hr hv hvq hvr) hvq hvr])
  have hi : q*(r*x)/s≤x := by
    apply Nat.le_of_mul_le_mul_right _ hs₀
    rw [Nat.div_mul_cancel hsx,mul_comm x,←mul_assoc]
    exact Nat.mul_le_mul_right x hle
  exact hk.not_ge ((increasing.monotone hi).trans
    (Nat.le_mul_of_pos_left _ (pair_gcd_pos h.hq.pos hr.pos hx)))

theorem First.triple_support (h : First p q z) (hq : 3≤q)
    (hl : 5007974400≤p*z) (ha : 3*z≤t) (hb : t≤5000000)
    (hh : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    ∃ r ∈ z.primeFactors, ∃ s ∈ z.primeFactors, r≠q ∧ s≠q ∧ s≠r := by
  have hz := h.hz
  obtain ⟨r,hr,x,hx⟩ := Nat.exists_prime_and_dvd (show z≠1 by omega)
  subst z
  obtain ⟨s,hs,hsq,hsr,_⟩ := h.triple_extra hq hr hl ha hb hh ho
  have hsm := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hs,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hs) r,
      show r*x≠0 by omega⟩
  by_cases hrq : r=q
  · obtain ⟨y,hy⟩ := Nat.dvd_of_mem_primeFactors hsm
    rw [hy] at h hl ha hh
    obtain ⟨v,hv,hvq,hvs,_⟩ := h.triple_extra hq (Nat.prime_of_mem_primeFactors hs) hl ha hb hh ho
    refine ⟨s,hsm,v,?_,hsq,hvq,hvs⟩
    rw [hy]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hv,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hv) _,by omega⟩
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨hr,dvd_mul_right _ _,by omega⟩,s,hsm,hrq,hsq,hsr⟩

end A211384Track20
#print axioms A211384Track20.erase_two
#print axioms A211384Track20.First.triple_extra
#print axioms A211384Track20.First.triple_support
