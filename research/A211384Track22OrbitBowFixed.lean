import A211384Track22OrbitBowAutomatic

/-!
# Eliminating the free choices of modulus and trial multiplier in the descent test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitBowBase (s j : Nat) := residual (a (j+1)) (a (s*j))

theorem orbit_bow_fixed (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1)
    (hj : 2 ≤ j) (hf : s*j=p-1) (hk : 2 ≤ s) (hi : j+1 ∣ n-1)
    (ht : Q s j*(Q s j*modulus (j+1))*modulus (j+1) < a (j+1)) :
    (Q s j-1)*orbitBowScale p n%orbitBowBase s j=1 ↔ a (j+1)=a j+1 := by
  let K := Q s j
  let D := modulus (j+1)
  let g := a (j+1)-a j
  have hK := q_pos (by omega : 0 < s) (by omega : 0 < j)
  have hg := increases j
  have h₀ := orbit_bow_automatic hK (Nat.sub_pos_of_lt hg)
    (by omega : a (j+1)=a j+(a (j+1)-a j))
  rw [quot] at h₀
  have h₁ := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ := Nat.mul_le_mul_left K (Nat.mul_le_mul_left K (by unfold g D;omega : g ≤ D))
  have h₃ := Nat.le_trans h₀ (Nat.mul_le_mul_left _ h₂)
  have h₄ : D < residual (orbitBowBase s j) K := by
    change K*(K*D)*D < a (j+1) at ht
    rw [Nat.mul_comm] at ht
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht h₃)
  have h₅ := modulus_pos (j+1)
  have h₆ := Nat.le_of_dvd (by
    unfold orbitBowBase
    apply Nat.pos_of_mul_pos_right (b:=Nat.gcd (a (j+1)) (a (s*j)))
    rw [residual_mul];exact positive (by omega)) (residual_dvd (orbitBowBase s j) K)
  unfold D K at *
  exact orbit_bow_detect hp hl hd hy hn hs hi hj hf hk
    (by unfold orbitBowBase;rw [hf];exact Nat.dvd_refl _)
    (residual_dvd ..) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_fixed
