import A211384Track22FiniteOrbitPrivateRate
import A211384Track22OrbitPrivateOverlap

/-!
# Paying for all shared terms leaves sources unique to a row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

def orbitPrivateCost (q z d : Nat) (S : Finset Nat) :=
  ∏ j∈S.erase d,a (q*(z/Nat.lcm d j))

theorem orbit_private_total (hq : 0<q) (hz : 0<z) (hd : d∣z)
    (hs : ∀ j∈S,j∣z) (hd' : d∈S)
    (hl : ∀ j∈S,d≠j → q<Nat.lcm d j) :
    0<orbitPrivateCost q z d S ∧ orbitPrivateCost q z d S≤a (z-1)^(S.card-1) := by
  constructor
  · apply Finset.prod_pos
    intro j hj
    have h₀ := Nat.lcm_dvd hd (hs j (Finset.mem_erase.mp hj).2)
    exact positive (Nat.mul_pos hq (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h₀) hz))
  have h₀ := Finset.prod_le_prod' (s:=S.erase d) (f:=fun j=>a (q*(z/Nat.lcm d j)))
    (g:=fun _=>a (z-1)) fun j hj=>orbit_private_cost hz hd (hs _ (Finset.mem_erase.mp hj).2)
      (hl _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm)
  rw [Finset.prod_const,Finset.card_erase_of_mem hd'] at h₀
  exact h₀

theorem orbit_private_only (hd : d∣z) (hj : j∣z) (hj' : j∈S) (hne : d≠j)
    (hx : x∈orbitPrivate q z (orbitPrivateCost q z d S) b (z/d)) :
    ¬x∣z/j := by
  intro he
  have h₀ := orbit_private_overlap (q:=q) hd hj (orbit_private_dvd hx) he
  apply (Finset.mem_filter.mp hx).2.2
  exact Nat.dvd_mul_right_of_dvd (dvd_trans h₀ (Finset.dvd_prod_of_mem
    (fun v=>a (q*(z/Nat.lcm d v))) (Finset.mem_erase.mpr ⟨hne.symm,hj'⟩))) _

end A211384Rounding
#print axioms A211384Rounding.orbit_private_total
#print axioms A211384Rounding.orbit_private_only
