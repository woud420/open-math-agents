import A211384Track22FiniteGreedyOriginWidePacketInduction

/-!
# Large products of small prime factors force large excess in the multiplier product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPacketPart (p z : Nat) :=
  ∏ r∈z.primeFactors,if (3*r)^3≤p ∨ (p*p<r^3 ∧ 3*r≤p) then r else 1

theorem origin_packet_primes (hp : 108≤p) (hv : (p/3)^k≤originPacketPart p z) :
    ∃ K,OriginPackets p z k K := by
  let S := z.primeFactors.filter (fun r=>(3*r)^3≤p ∨ (p*p<r^3 ∧ 3*r≤p))
  have hs : S⊆z.primeFactors := Finset.filter_subset _ _
  have he : ∀ r∈S,∀ s∈S,r≠s → Nat.Coprime r s := by
    intro r hr s ht
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp (hs hr)).1
      (Nat.mem_primeFactors.mp (hs ht)).1).mpr
  have h₁ : originPacketPart p z=∏ r∈S,r := by
    unfold originPacketPart
    rw [show S=_ from rfl,Finset.prod_filter]
  have hb : p*p<(p/3)^3 := by
    have h₂ := Nat.mul_le_mul (show p≤4*(p/3) by omega) (show p≤4*(p/3) by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_right (show 16<p/3 by omega)
      (show 0<p/3*(p/3) by exact Nat.mul_pos (by omega) (by omega))
    apply lt_of_le_of_lt h₂
    rw [show 4*(p/3)*(4*(p/3))=16*(p/3*(p/3)) by ring,show (p/3)^3=p/3*(p/3*(p/3)) by ring]
    exact h₃
  rw [h₁] at hv
  obtain ⟨K,o⟩ := origin_packet_induction (by omega) hb he
    (fun _ h=>(Finset.mem_filter.mp h).2) hv
  refine ⟨K,o.size,o.coprime,?_⟩
  intro r hr
  obtain ⟨hr,ha,hu,hb⟩ := o.admissible _ hr
  exact ⟨hr,ha,Nat.dvd_trans hu (Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd z)),hb⟩

theorem Peak.origin_packet_product (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hv : (p/3)^k≤originPacketPart p z) (hk : 4≤k)
    (hi : k*k+1≤ i) (ha : 24*(i*i)≤p) :
    a z^4*a (p*z)^(k-4)*a (z-1)^((2*(i-k*k)-1)*k)<originDebtQ p (p*z)^4 := by
  have h₁ := Nat.mul_le_mul hk hk
  have h₂ := Nat.mul_le_mul (show 17≤ i by omega) (show 17≤ i by omega)
  obtain ⟨K,o⟩ := origin_packet_primes (by omega) hv
  exact h.origin_outer_product hz hs hf hh o.coprime o.admissible hk o.size.ge hi ha

end A211384Rounding
#print axioms A211384Rounding.origin_packet_primes
#print axioms A211384Rounding.Peak.origin_packet_product
