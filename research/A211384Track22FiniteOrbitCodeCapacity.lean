import A211384Track22FiniteOrbitCodeRecover

/-!
# A product bound from the possible source choices at each prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_capacity (S D : Finset Nat) (T : Nat → Finset Nat)
    (h : ∀ y∈S, ∃ f : Nat → Nat, (∀ u, f u∈T u) ∧ D.lcm f=y) :
    S.card≤∏ u∈D,(T u).card := by
  classical
  choose f hf he using fun y : ↥S=>h y.val y.property
  let g : ↥S → ((u : ↥D) → ↥(T u.val)) := fun y u=>⟨f y u.val,hf y u.val⟩
  have hi : Function.Injective g := by
    intro x y hh
    apply Subtype.ext
    rw [←he x,←he y]
    apply Finset.lcm_congr rfl
    exact fun u hu=>congrArg Subtype.val (congrFun hh ⟨u,hu⟩)
  have hc := Fintype.card_le_of_injective g hi
  rw [Fintype.card_pi,Fintype.card_coe] at hc
  rw [←Finset.prod_coe_sort D (fun i=>(T i).card)]
  simpa only [Fintype.card_coe] using hc

def orbitCodeRange (q z i : Nat) : Finset Nat :=
  z.divisors.filter fun y=>24*i*(z/y)≤q

def orbitCodeBound (q z t b : Nat) :=
  ∏ u∈(residual (Q q z) t).primeFactors,((orbitCodeSites q z b u).card+1)

theorem Peak.orbit_code_capacity (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hb : t*Nat.lcmUpto b^(z.log2+2)≤a (z-1)^(i-2)) :
    (orbitCodeRange q z i).card≤orbitCodeBound q z t b := by
  refine le_trans (A211384Rounding.orbit_code_capacity _ (residual (Q q z) t).primeFactors
    (fun u=>insert 1 (orbitCodeSites q z b u)) ?_) ?_
  · intro y hy
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hy
    exact h.orbit_code_recover hz hs hf hh hi hp hq hw ht hb (Nat.mem_divisors.mp hd).1 hl
  exact Finset.prod_le_prod' (fun u _=>Finset.card_insert_le ..)

end A211384Rounding
#print axioms A211384Rounding.orbit_code_capacity
#print axioms A211384Rounding.Peak.orbit_code_capacity
