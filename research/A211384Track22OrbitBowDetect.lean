import A211384Track22OrbitBowExact

/-!
# A prescribed residue detects the earlier greedy increment at every proper divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_detect (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1)
    (he : i ∣ n-1) (hj : 2 ≤ j) (hf : s*j=p-1) (hk : 2 ≤ s)
    (hb : b ∣ residual (a i) (a (p-1))) (hg : b ∣ a (j+1)) (hv : 1 < b)
    (hm : modulus (j+1) ≤ residual b (Q s j)) :
    (Q s j-1)*orbitBowScale p n%b=1 ↔ a (j+1)=a j+1 := by
  have h₀ := Nat.dvd_trans hb (orbit_bow_moduli hp hl hd hy hn hs he)
  have h₁ := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at h₁
  have h₄ := quotient_spacing (by omega : 0 < j) (by decide) hk
  have h₅ := orbit_junction_two (by omega : 0 < j)
  exact orbit_bow_exact_step (prime_step hp hl) (by rw [quot,hf]) hg h₀
    (increases j) (by omega) hv (by omega)

theorem orbit_bow_disjoint {X K T F E : Nat}
    (hx : X=K*F+1) (hd : b ∣ E) (hb : b ∣ X*T+1)
    (hf : F < E) (hk : 1 < K) (hl : 1 < b)
    (hm : (K-1)*T%b=1) :
    Nat.Coprime (residual b K) F := by
  have h₁ := (orbit_bow_exact hx rfl hd hb hf hk hl).mp hm
  have h₂ := Nat.dvd_trans (residual_dvd b K) hd
  have h₃ := Nat.dvd_trans (Nat.gcd_dvd_left (residual b K) F) h₂
  have h₄ := Nat.dvd_trans (Nat.gcd_dvd_left (residual b K) F) h₁
  have h₅ := Nat.dvd_sub (Nat.dvd_sub h₃ (Nat.gcd_dvd_right ..)) h₄
  rw [show E-F-(E-F-1)=1 by omega] at h₅
  exact Nat.eq_one_of_dvd_one h₅

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_detect
#print axioms A211384Rounding.orbit_bow_disjoint
