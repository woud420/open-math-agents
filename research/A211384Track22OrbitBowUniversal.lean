import A211384Track22OrbitBowScaleFactor

/-!
# A greedy test at each pair of neighboring divisors on the predecessor side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitBowScale (p n : Nat) := (a n/a p-1)/a (p-1)

theorem orbit_bow_moduli (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1)
    (he : i ∣ n-1) :
    residual (a i) (a (p-1)) ∣ a p*orbitBowScale p n+1 := by
  obtain ⟨T,_,ht,_,hv⟩ := orbit_bow_scale_factor hp hl hd hy hn hs
  unfold orbitBowScale
  rw [ht,Nat.mul_div_cancel_left _ (positive (by omega)),Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (positive (by omega))]
  exact hv i he

theorem orbit_bow_universal (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1)
    (he : i ∣ n-1) (hj : 2 ≤ j) (hf : s*j=p-1) (hk : 2 ≤ s)
    (hb : b ∣ residual (a i) (a (p-1))) (hg : b ∣ a (j+1))
    (hu : 0 < u) (hw : u < b) (hm : u*orbitBowScale p n%b=v)
    (ht : v*(Q s j*modulus (j+1)-1) < b+u)
    (hv : u < v*(2*Q s j-1)) :
    a (j+1)=a j+1 ∧ u=v*(Q s j-1) := by
  have h₀ := Nat.dvd_trans hb (orbit_bow_moduli hp hl hd hy hn hs he)
  have h₁ := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ := Nat.mul_le_mul_left (Q s j) (by omega : a (j+1)-a j ≤ modulus (j+1))
  have h₃ := Nat.mul_le_mul_left v (Nat.sub_le_sub_right h₂ 1)
  have h₄ := quotient_spacing (by omega : 0 < j) (by decide) hk
  have h₅ := orbit_junction_two (by omega : 0 < j)
  exact orbit_bow_force (prime_step hp hl) (by rw [quot,hf]) hg h₀ hm
    (increases j) (by omega) hu hw (by omega) hv

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_moduli
#print axioms A211384Rounding.orbit_bow_universal
