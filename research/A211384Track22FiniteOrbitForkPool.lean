import A211384Track22FiniteOrbitForkForce
import A211384Track22OrbitForkSpacing

/-!
# Counting the available multipliers for a forced pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitForkPool (q z b : Nat) :=
  z.divisors.filter fun x=>z-1≤q*x ∧ b<multiplier (q*x)

def orbitForkSet (q z b d : Nat) :=
  (orbitForkPool q z b).filter fun x=>x∣z/d

theorem orbit_fork_member (hz : 1<z) (hd : d∣z) (hr : r∣z/d)
    (ha : r≤q*(z/d)/(z-1)) (hb : b<multiplier (q*(z/d/r))) :
    z/d/r∈orbitForkSet q z b d := by
  have hz' := Nat.zero_lt_of_lt hz
  have hw := Nat.div_dvd_of_dvd hd
  have hx := Nat.div_dvd_of_dvd hr
  have hr' := Nat.pos_of_dvd_of_pos hr (Nat.pos_of_dvd_of_pos hw hz')
  have h₀ := (Nat.le_div_iff_mul_le (by omega : 0<z-1)).mp ha
  have h₁ : z-1≤q*(z/d/r) := by
    apply Nat.le_of_mul_le_mul_left _ hr'
    rw [Nat.mul_left_comm r q,Nat.mul_div_cancel' hr]
    exact h₀
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_trans hx hw,hz'.ne'⟩,h₁,hb⟩,hx⟩

theorem OrbitForkPair.two (h : OrbitForkPair q z (z/d) b r s)
    (hz : 1<z) (hd : d∣z) : 2≤(orbitForkSet q z b d).card := by
  obtain ⟨hr,hs,_,hl,ha,_,_,hb,hc⟩ := h
  have hy := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (Nat.zero_lt_of_lt hz)
  have he : z/d/r≠z/d/s := by
    intro he
    have h₀ := Nat.div_div_self hr hy.ne'
    rw [he,Nat.div_div_self hs hy.ne'] at h₀
    omega
  rw [←Finset.card_pair he]
  exact Finset.card_le_card (Finset.insert_subset (orbit_fork_member hz hd hr
    (le_trans hl.le ha) hb) (Finset.singleton_subset_iff.mpr (orbit_fork_member hz hd hs ha hc)))

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_member
#print axioms A211384Rounding.OrbitForkPair.two
