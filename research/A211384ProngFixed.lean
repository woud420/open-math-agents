import A211384ProngRect

/-!
# An integer bound on H using two fixed prime rectangles

For p≥100 put E=⌊p²/2⌋.  Suppose a prime s with
1.25≤s/p≤4/3 and .025≤(E mod s)/p≤.05 exists.
If N primes t satisfy 1.05≤t/p≤1.1 and .2≤(E mod t)/p≤.35,
then N³≤125 p² H² at any nonconstant short half interval.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem fixed {p j s : ℕ} (hp : p.Prime) (hp₀ : 100≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hs : s.Prime)
    (h₀ : 5*p≤4*s) (h₁ : 3*s≤4*p)
    (h₂ : p≤40*(p^2/2%s)) (h₃ : 20*(p^2/2%s)≤p)
    (S : Finset ℕ)
    (hS : ∀ t∈S, t.Prime ∧ 21*p≤20*t ∧ 10*t≤11*p ∧
      p≤5*(p^2/2%t) ∧ 20*(p^2/2%t)≤7*p) :
    S.card^3≤125*p^2*(scale p)^2 := by
  obtain ⟨hl,hr,_⟩ := outer_rect hp₀ h₀ h₁ h₂ h₃
  refine cubic_pack hp (by omega) hu hj hw hne hs' hs (by omega) hl hr S
    (fun t => 2*(p^2/2/t)) ?_
  intro t ht
  obtain ⟨ht',h₄,h₅,h₆,h₇⟩ := hS t ht
  exact ⟨ht',by omega,by omega,dvd_mul_right ..,
    inner_rect hp₀ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩

theorem fixed_exact {p j s : ℕ} (hp : p.Prime) (hp₀ : 100≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (ha : a (p^2)=a p^2)
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hs : s.Prime)
    (h₀ : 5*p≤4*s) (h₁ : 3*s≤4*p)
    (h₂ : p≤40*(p^2/2%s)) (h₃ : 20*(p^2/2%s)≤p)
    (S : Finset ℕ)
    (hS : ∀ t∈S, t.Prime ∧ 21*p≤20*t ∧ 10*t≤11*p ∧
      p≤5*(p^2/2%t) ∧ 20*(p^2/2%t)≤7*p) :
    S.card^3≤125*p^2 := by
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp (by omega) ha,OMA.A211384.prime_increment p (by omega) hp];ring
  have hh := fixed hp hp₀ hu hj hw hne hs' hs h₀ h₁ h₂ h₃ S hS
  rwa [one_scale hp (by omega) hu ha,one_pow,mul_one] at hh

#print axioms fixed
#print axioms fixed_exact
end A211384Prong
