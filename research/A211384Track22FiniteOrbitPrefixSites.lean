import A211384Track22FiniteOrbitPrefixCovers
import A211384Track22FiniteTieSupply

/-!
# Every remaining multiplier lies on the same prime power chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitUniqueSites (p z i : Nat) :=
  tieSupply p z (orbitOther p z i*a z)

theorem orbit_unique_sites (hp : IsPrime p) (hz : 1<z) (hi : i∈primeRows z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    orbitUnique p z i∣tieGreedy p (orbitUniqueSites p z i) := by
  have hz' := Nat.zero_lt_of_lt hz
  have h₀ := tie_supply_dvd hp hz' (show a z∣orbitOther p z i*a z from Nat.dvd_mul_left ..)
  rw [orbit_unique_mod hp hz hi he ha] at h₀
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos
    (face_old_pos (Nat.zero_lt_of_lt hp.large) hz' (Finset.erase_subset i (primeRows z)))
    (positive hz')) h₀

theorem orbit_unique_power (hp : 0<p) (hz : 0<z)
    (hj : j∈orbitUniqueSites p z i) : ∃ k,0<k ∧ z=(z/i)^k*j := by
  obtain ⟨hj,hl,hd,hu⟩ := tie_supply_iff.mp hj
  obtain ⟨d,hd⟩ := hd
  have hg : 1<d := by
    by_contra! hh
    rcases (by omega : d=0 ∨ d=1) with rfl|rfl <;> simp at hd <;> omega
  suffices h : ∀ x, 0<x → x∣d → ∃ k,x=(z/i)^k by
    obtain ⟨k,hk⟩ := h d (by omega) (dvd_refl _)
    exact ⟨k,by by_contra! hh;rw [show k=0 by omega,Nat.pow_zero] at hk;omega,
      by rw [←hk,Nat.mul_comm];exact hd⟩
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx hv
    by_cases he : x=1
    · exact ⟨0,by simp [he]⟩
    obtain ⟨r,v,hr,hrv,_⟩ := prime_deletion (show 1<x by omega) (one_dvd x)
    have hv' := Nat.pos_of_mul_pos_left (show 0<r*v by omega)
    have h₁ : v<x := by rw [hrv];exact lt_index hr.large hv'
    have h₂ : v∣d := Nat.dvd_trans (by rw [hrv];exact Nat.dvd_mul_left .. : v∣x) hv
    obtain ⟨k,hk⟩ := ih v h₁ hv' h₂
    obtain ⟨u,hu'⟩ := Nat.dvd_trans (by rw [hrv];exact Nat.dvd_mul_right .. : r∣x) hv
    have hw : z=r*(j*u) := by rw [hd,hu',Nat.mul_left_comm]
    have hw' := Nat.pos_of_mul_pos_left (show 0<r*(j*u) by omega)
    have hw₀ : j*u∈primeRows z := (prime_rows_iff hz).mpr
      (prime_cut_of_eq hr hw ⟨hw',by rw [hw];exact lt_index hr.large hw',
        by rw [hw];exact Nat.dvd_mul_left ..⟩)
    have he' : j*u=i := by
      by_contra hn
      have hc : cofaceFree p z (j*u)∣orbitOther p z i :=
        Finset.dvd_lcm (f:=cofaceFree p z) (Finset.mem_erase.mpr ⟨hn,hw₀⟩)
      exact hu (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p (Nat.dvd_mul_right j u)))
        ((residual_spec (positive (Nat.mul_pos hp hw'))).mp hc))
    have h₃ : z/i=r := by rw [←he',hw,Nat.mul_div_cancel _ hw']
    exact ⟨k+1,by rw [hrv,hk,Nat.pow_succ',←h₃]⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_unique_sites
#print axioms A211384Rounding.orbit_unique_power
