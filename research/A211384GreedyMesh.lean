import A211384GreedyClose

/-!
# Two simultaneous congruences on the jump from any earlier multiple
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def entry (n i : ℕ) := (M n).gcd (M i)
def exitStep (n i : ℕ) := (M (n-1)).gcd (M i)

theorem jump_mesh {n i : ℕ} (hi : 3≤ i) (hl : i < n) (hu : Bad n) :
    let T := a n-a i
    let B := entry n i
    let C := exitStep n i
    B∣T ∧ C∣T-1 ∧ B.Coprime C ∧ T≤cost i (n-1-i)+1 := by
  intro T B C
  have h₀ := unit_coprime (by omega) hu
  have h₁ := hu.2.2.2.2
  have h₂ := greedy_ceiling (by omega : 2≤ i) hl hu
  have h₃ := modulus_dvd hi
  have h₄ : T-1=a (n-1)-a i := by unfold T;omega
  have h₅ : B∣a n := (Nat.gcd_dvd_left ..).trans (modulus_dvd (by omega))
  have h₆ : C∣a (n-1) := (Nat.gcd_dvd_left ..).trans (modulus_dvd (by omega))
  exact ⟨Nat.dvd_sub h₅ ((Nat.gcd_dvd_right ..).trans h₃),by rw [h₄]; exact Nat.dvd_sub h₆ ((Nat.gcd_dvd_right ..).trans h₃),
    (h₀.of_dvd_left (Nat.gcd_dvd_left ..)).of_dvd_right (Nat.gcd_dvd_left ..),
    by unfold T;omega⟩

theorem jump_mesh_at {n i : ℕ} (hi : 26≤ i) (hl : i < n) (hu : Bad n)
    (hm : ¬Earlier n) :
    let T := a n-a i
    let B := entry n i
    let C := exitStep n i
    ∃ u v, T=B*u ∧ T=C*v+1 ∧ n-i+((n-1)/2-i/2)≤T ∧
      T≤cost i (n-1-i)+1 ∧ (i+1<n → 0<v) := by
  intro T B C
  obtain ⟨⟨u,hu'⟩,⟨v,hv⟩,_,hb⟩ := jump_mesh (by omega : 3≤ i) hl hu
  have h₀ := jump_count hi hm (l:=n-1-i) (by omega)
  rw [Nat.add_sub_of_le (show i ≤ n-1 by omega)] at h₀
  have h₁ := hu.2.2.2.2
  have h₂ : n-i+((n-1)/2-i/2)≤T := by unfold T;omega
  change T-1=C*v at hv
  refine ⟨u,v,hu',by omega,h₂,hb,?_⟩
  intro h
  exact Nat.pos_of_mul_pos_left (show 0<C*v by omega)

#print axioms jump_mesh_at
end A211384Greedy
