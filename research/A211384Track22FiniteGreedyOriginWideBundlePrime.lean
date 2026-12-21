import A211384Track22FiniteGreedyOriginWideBundleInduction

/-!
# The small prime part of the radical
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originBundlePart (p z : Nat) :=
  ∏ r∈z.primeFactors,if 3*r≤p then r else 1

theorem origin_bundle_primes (hp : 108≤p) (hv : (p/3)^k≤originBundlePart p z) :
    ∃ K,OriginBundles p z k K := by
  let S := z.primeFactors.filter (fun r=>3*r≤p)
  have hs : S⊆z.primeFactors := Finset.filter_subset _ _
  have he : ∀ r∈S,∀ s∈S,r≠s → Nat.Coprime r s := by
    intro r hr s ht
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp (hs hr)).1
      (Nat.mem_primeFactors.mp (hs ht)).1).mpr
  have h₁ : originBundlePart p z=∏ r∈S,r := by
    unfold originBundlePart
    rw [show S=_ from rfl,Finset.prod_filter]
  have hb : p/3<(p/3)^2 := by
    rw [sq]
    exact lt_mul_of_one_lt_left (by omega) (by omega)
  rw [h₁] at hv
  obtain ⟨K,o⟩ := origin_bundle_induction (by omega) hb he
    (fun _ h=>(Finset.mem_filter.mp h).2) hv
  refine ⟨K,o.size,o.coprime,?_⟩
  intro r hr
  obtain ⟨hr,ha,hu,hb⟩ := o.admissible _ hr
  exact ⟨hr,ha,Nat.dvd_trans hu (Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd z)),hb⟩


variable {S K : Finset Nat}

theorem origin_bundle_dvd (he : ∀ r∈S,∀ s∈S,r≠s → Nat.Coprime r s)
    (hh : ∀ r∈S,r∣z) : (∏ r∈S,r)∣z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    have hc : Nat.Coprime r (∏ s∈S,s) :=
      Nat.Coprime.prod_right (fun s hs=>he r (Finset.mem_insert_self ..)
        s (Finset.mem_insert_of_mem hs) (by rintro rfl;contradiction))
    rw [Finset.prod_insert hr]
    exact hc.mul_dvd_of_dvd_of_dvd (hh _ (Finset.mem_insert_self ..))
      (ih (fun _ h₁ _ h₂=>he _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂))
        (fun _ h=>hh _ (Finset.mem_insert_of_mem h)))

theorem OriginBundles.dvd (o : OriginBundles p z k K) (hs : S⊆K) : (∏ r∈S,r)∣z :=
  origin_bundle_dvd (fun _ h₁ _ h₂=>o.coprime _ (hs h₁) _ (hs h₂))
    (fun _ h=>(o.admissible _ (hs h)).2.2.1)

end A211384Rounding
#print axioms A211384Rounding.origin_bundle_primes
#print axioms A211384Rounding.origin_bundle_dvd
#print axioms A211384Rounding.OriginBundles.dvd
