import A211384Track22FiniteOrbitForkExclude
import A211384Track22OrbitForkRoom

/-!
# Rounding multiple steps on a common interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_round (hq : 300≤q) (hr : 3≤r)
    (hl : r<s) (_hm : s≤q) (he : 2*q≤r*s) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧ q<u*r ∧ q<v*s ∧ 5*(u*v)≤4*q := by
  obtain ⟨u,hu,ho,h₁,h₂⟩ := odd_above (by omega : 0<r) (Nat.succ_pos q)
  obtain ⟨v,hv,h₃,h₄⟩ := ceil_mul (by omega : 0<s) (Nat.succ_pos q)
  refine ⟨u,v,hu,hv,ho,h₁,h₃,?_⟩
  have h₅ := hr
  by_cases hs : q<2*s
  · have h₆ : v≤2 := by
      by_contra! hh
      have := Nat.mul_le_mul_right s (show 3≤v by omega)
      omega
    have h₇ := Nat.mul_le_mul_left (u-2) h₅
    rw [Nat.sub_mul,Nat.sub_mul] at h₇
    have h₈ := Nat.mul_le_mul_left u h₆
    omega
  have h₆ : 4≤r := by
    by_contra! hh
    have := Nat.mul_le_mul_right s (show r≤3 by omega)
    omega
  have h₇ : 24≤s := by
    by_contra! hh
    have := Nat.mul_le_mul (show r≤23 by omega) (show s≤23 by omega)
    omega
  have h₈ := Nat.mul_le_mul (by omega : u*r≤q+2*r) (by omega : v*s≤q+s)
  rw [Nat.mul_mul_mul_comm u r v s] at h₈
  have h₁₀ := Nat.mul_le_mul_left q he
  have h₁₁ := Nat.mul_le_mul_right (q*s) h₆
  have h₁₂ := Nat.mul_le_mul_right (q*r) h₇
  have h₁₃ := Nat.mul_le_mul_right (r*s) hq
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<r) (by omega : 0<s))
  nlinarith only [h₈,h₁₀,h₁₁,h₁₂,h₁₃,Nat.zero_le (q*(r*s))]

theorem orbit_fork_roof (hz : 27≤z) (hy : 0<y)
    (hx : y=r*x) (hh : q*y/(z-1)<u*r) : q*x≤u*(z-1) := by
  have h₀ := Nat.pos_of_mul_pos_right (show 0<r*x by omega)
  have h₁ := (Nat.div_lt_iff_lt_mul (by omega : 0<z-1)).mp hh
  rw [hx,Nat.mul_left_comm q,Nat.mul_comm u r,Nat.mul_assoc r] at h₁
  exact Nat.le_of_mul_le_mul_left h₁.le h₀

theorem orbit_fork_inside (hz : 27≤z)
    (hw : y=s*w) (ha : z<q*w) : s≤q*y/(z-1) := by
  have h₀ := Nat.mul_le_mul_left s (show z-1≤q*w by omega)
  rw [Nat.mul_left_comm s q,←hw] at h₀
  exact (Nat.le_div_iff_mul_le (by omega : 0<z-1)).mpr h₀

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_round
#print axioms A211384Rounding.orbit_fork_roof
#print axioms A211384Rounding.orbit_fork_inside
