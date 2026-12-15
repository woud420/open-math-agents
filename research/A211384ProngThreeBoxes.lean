import A211384ProngPlateau

/-!
# A test using three primes at any bad prime square

Suppose A=a(p²)=a(p(p−1))+X and there are two disjoint intervals
[kt,(k+1)(t−1)] with k even and t>p prime inside an interval
[2i(s−1),2is] with s>p prime, all in [p(p−1),p²). Assume
A≤a(t−1)² and A≤a(s−1)² for these three primes.

Then either the doubling quotient is constant on the half interval
or the rise on the half interval exceeds Y. At exact squares the
three inequalities on A hold automatically.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem three_boxes {p j t k r f s i : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (ht : t.Prime) (hpt : p<t) (hT : a (p^2)≤a (t-1)^2)
    (hr : r.Prime) (hpr : p<r) (hR : a (p^2)≤a (r-1)^2)
    (hs : s.Prime) (hps : p<s) (hS : a (p^2)≤a (s-1)^2)
    (hk : 2∣k) (hf : 2∣f)
    (hl : p*(p-1)≤2*(i*(s-1))) (hu' : 2*(i*s)<p^2)
    (hl' : 2*(i*(s-1))≤k*t) (hm : k*t<(k+1)*(t-1))
    (hsep : (k+1)*(t-1)≤f*r) (hm' : f*r<(f+1)*(r-1))
    (hu'' : (f+1)*(r-1)≤2*(i*s)) :
    mult 2 (p*j)=mult 2 (p*j+j) ∨ a (p-1)<a (p*j+j)-a (p*j) := by
  by_contra! h
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  obtain ⟨d,hd,hall⟩ := upper_plateau (i:=i) hp hp₀ hu hj hw h.1 h.2 hs hps (by omega) (by omega) hS
  have h₀ : 2∣t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega);omega
  have h₁ : 2∣r-1 := by obtain ⟨m,hm⟩ := hr.odd_of_ne_two (by omega);omega
  obtain ⟨x,hx⟩ := dvd_mul_of_dvd_left hk t
  obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right h₀ (k+1)
  obtain ⟨z,hz⟩ := dvd_mul_of_dvd_left hf r
  obtain ⟨w,hw'⟩ := dvd_mul_of_dvd_right h₁ (f+1)
  obtain ⟨C,u,q,h₂,h₃,h₄,h₅⟩ := nested hp₀ ht hw hT hpt (hl.trans hl') hm
    (by omega) hk hx hy (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
  obtain ⟨D,v,Q,h₆,h₇,h₈,h₉⟩ := nested hp₀ hr hw hR hpr (by omega) hm'
    (by omega) hf hz hw' (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
  have h₁₀ := nested_arith h₂ h₃ h₆ h₇ (increasing.monotone hsep) h₄ h₅ h₈ h₉
  have h₁₁ := increasing.monotone (hl.trans hl')
  have h₁₂ := increasing (hu''.trans_lt hu')
  have := OMA.A211384.prime_increment p hp₀ hp
  omega

theorem three_exact {p j t k r f s i : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (ha : a (p^2)=a p^2)
    (ht : t.Prime) (hpt : p<t)
    (hr : r.Prime) (hpr : p<r)
    (hs : s.Prime) (hps : p<s)
    (hk : 2∣k) (hf : 2∣f)
    (hl : p*(p-1)≤2*(i*(s-1))) (hu' : 2*(i*s)<p^2)
    (hl' : 2*(i*(s-1))≤k*t) (hm : k*t<(k+1)*(t-1))
    (hsep : (k+1)*(t-1)≤f*r) (hm' : f*r<(f+1)*(r-1))
    (hu'' : (f+1)*(r-1)≤2*(i*s)) :
    mult 2 (p*j)=mult 2 (p*j+j) ∨ a (p-1)<a (p*j+j)-a (p*j) := by
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,h₀];ring
  have h₁ (x : ℕ) (hx : p<x) : a (p^2)≤a (x-1)^2 := by
    rw [ha];exact Nat.pow_le_pow_left (increasing.monotone (by omega)) _
  exact three_boxes hp hp₀ hu hj hw ht hpt (h₁ _ hpt) hr hpr (h₁ _ hpr)
    hs hps (h₁ _ hps) hk hf hl hu' hl' hm hsep hm' hu''

#print axioms three_boxes
#print axioms three_exact
end A211384Prong
