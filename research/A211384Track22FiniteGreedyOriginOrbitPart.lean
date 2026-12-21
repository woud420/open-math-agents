import A211384Track22FiniteGreedyOriginOrbit

/-!
# Partition each stripped loss by the target maximizing each prime valuation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat→Nat}

def originOrbitPart (f : Nat→Nat) (j x : Nat) :=
  ∏ t∈x.primeFactors with f t=j,t^(x.factorization t)

theorem origin_orbit_part_mul (hx : 0<x) {l : Finset Nat} (hf : ∀ t,f t∈l) :
    ∏ j∈l,originOrbitPart f j x=x := by
  unfold originOrbitPart
  rw [Finset.prod_fiberwise_of_maps_to (fun t (_ : t∈x.primeFactors)=>hf t)]
  exact (Nat.prod_primeFactors_pow_factorization hx.ne').symm

theorem origin_orbit_part_coprime (f : Nat→Nat) (hj : j≠k) (x y : Nat) :
    Nat.Coprime (originOrbitPart f j x) (originOrbitPart f k y) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro t ht
  apply Nat.coprime_prod_right_iff.mpr
  intro s hs
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
  obtain ⟨hs,hu⟩ := Finset.mem_filter.mp hs
  exact Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp ht).1 (Nat.mem_primeFactors.mp hs).1
    (by rintro rfl;exact hj (he.symm.trans hu))

theorem origin_orbit_part_dvd
    (h : ∀ t∈x.primeFactors,f t=j → t^(x.factorization t)∣y) :
    originOrbitPart f j x∣y := by
  suffices ∀ l : Finset Nat,l⊆x.primeFactors → (∀ t∈l,f t=j) →
      (∏ t∈l,t^(x.factorization t))∣y from
    this _ (Finset.filter_subset ..) (fun _ ht=>(Finset.mem_filter.mp ht).2)
  intro l
  induction l using Finset.induction_on with
  | empty => simp
  | @insert t l hn ih =>
    intro hl hf
    have hs := (Finset.insert_subset_iff.mp hl).2
    have ht := (Finset.insert_subset_iff.mp hl).1
    rw [Finset.prod_insert hn]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h t ht (hf t (Finset.mem_insert_self ..)))
      (ih hs (fun _ hu=>hf _ (Finset.mem_insert_of_mem hu)))
    apply Nat.coprime_prod_right_iff.mpr
    exact fun s hu=>Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp ht).1
      (Nat.mem_primeFactors.mp (hs hu)).1 (by rintro rfl;exact hn hu)

def OriginOrbitMap (p z : Nat) (f : Nat→Nat) :=
  ∀ t,f t∈originCaps p z ∧
    ∀ j∈originCaps p z,(a (p*j)).factorization t≤(a (p*f t)).factorization t

theorem origin_orbit_map (p z : Nat) (he : (originCaps p z).Nonempty) :
    ∃ f,OriginOrbitMap p z f := by
  choose f hf hu using fun t=>Finset.exists_max_image (originCaps p z)
    (fun j=>(a (p*j)).factorization t) he
  exact ⟨f,fun t=>⟨hf t,hu t⟩⟩

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_part_mul
#print axioms A211384Rounding.origin_orbit_part_coprime
#print axioms A211384Rounding.origin_orbit_part_dvd
#print axioms A211384Rounding.origin_orbit_map
