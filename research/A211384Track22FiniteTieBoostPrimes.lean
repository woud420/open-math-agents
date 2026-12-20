import A211384Track22FiniteTieBoostLength

/-!
# A power bound on the full prefix using the count of odd factors alone
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_boost_count (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c) (hq : z<q)
    (hk : 4*(3*Nat.log 2 z-1)≤2^k+1)
    (hx : x∣z) (ho : ¬2∣x) (hw : 4*k+1≤x.primeFactorsList.length)
    (hd : d≤2*q) (hl : 1<d) : Q 2 d ≤ Q 2 z^3 := by
  have hpx : x≠0 := by intro hh;rw [hh] at ho;exact ho (dvd_zero _)
  have hv (i : Nat) (hi : i∈x.primeFactorsList) : 3≤ i ∧ ¬2∣i := by
    have ht := Nat.prime_of_mem_primeFactorsList hi
    have hu := Nat.dvd_of_mem_primeFactorsList hi
    have hh : ¬2∣i := fun ha => ho (Nat.dvd_trans ha hu)
    have := ht.two_le
    exact ⟨by omega,hh⟩
  obtain ⟨b,u,r,ht,hb,hr,ho,he⟩ := tie_list_odd hv hw
    (by rwa [Nat.prod_primeFactorsList hpx]) (by omega : 0<z)
  exact h.tie_uniform hz hc hs hf hq ht hb hr ho he hk
    (Nat.le_trans hd (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right q hb))) hl

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_boost_count
