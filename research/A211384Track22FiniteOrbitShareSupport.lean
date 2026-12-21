import A211384Track22FiniteOrbitShareCap

/-!
# Counting the prime deletions after separating one prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_share_subset (hp : IsPrime r) (hx : 0<x) :
    (x.primeFactors.erase r).card+1≤(r*x).primeFactors.card := by
  have hr := hp.large
  have hv := Nat.mul_pos (by omega : 0<r) hx
  have he : insert r (x.primeFactors.erase r)⊆(r*x).primeFactors := by
    intro s hs
    rcases Finset.mem_insert.mp hs with he|he
    · subst s
      exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp,Nat.dvd_mul_right ..,by omega⟩
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp he).2
    exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_mul_left_of_dvd hd _,by omega⟩
  have hh := Finset.card_le_card he
  rwa [Finset.card_insert_of_notMem (by simp)] at hh

theorem orbit_share_weight_simple (ht : 0<t) :
    orbitWeight r x t≤(x.primeFactors.erase r).card*t := by
  unfold orbitWeight
  apply le_trans (Finset.sum_le_sum (g:=fun _=>t) (fun _ _=>by unfold orbitTax;split <;> omega))
  rw [Finset.sum_const,smul_eq_mul]

theorem OrbitCount.share (h : OrbitCount w (k+1)) (ht : 0<t) :
    OrbitCover w t (k*t) := by
  intro d hd he
  let r := d.minFac
  have hp := Nat.minFac_prime (by omega : d≠1)
  obtain ⟨x,hx⟩ := Nat.minFac_dvd d
  change d=r*x at hx
  have hr : IsPrime r := prime_iff.mpr hp
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  refine ⟨r,x,hr,hx,?_,?_⟩
  · intro s hs
    obtain ⟨hu,hv⟩ := Finset.mem_erase.mp hs
    have h₀ := (Nat.mem_primeFactors.mp hv).2.1
    have hl : r≤s := Nat.minFac_le_of_dvd (Nat.mem_primeFactors.mp hv).1.two_le
      (by rw [hx];exact Nat.dvd_mul_left_of_dvd h₀ _)
    have := hr.large
    omega
  have h₀ := h d hd he
  rw [hx] at h₀
  have := orbit_share_subset hr hx'
  exact le_trans (orbit_share_weight_simple ht) (Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.orbit_share_subset
#print axioms A211384Rounding.orbit_share_weight_simple
#print axioms A211384Rounding.OrbitCount.share
