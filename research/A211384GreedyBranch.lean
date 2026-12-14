import A211384GreedyParity

/-!
# Removing the odd-coefficient alternative with the two-adic valuation
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem orbit_of_small_two {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hk : a (p-1)=K*a (q-1)) (hl : a (p+1)=(K+2)*a q)
    (hle : K+2<2*a q) (hL : 2∣K+2)
    (h : ¬∀ t : ℕ, (2:ℕ)^(t+2)∣K+2 ↔ (2:ℕ)^t∣a (q-1)) :
    family (K+2) (a q) := by
  rcases scaled_pair hp hq hq₀ he hu ha hk hl hle with h'|⟨P,hP,h'⟩
  · exact h'
  exfalso
  have h₀ := (pair_mod hp hq he hq₀).2.2.2.2.2.2.1
  have h₁ := OMA.A211384.prime_increment q (by omega) hq
  have h₂ : (a q:ℤ)-1=a (q-1) := by omega
  have h₃ := odd_pair (L:=(K:ℤ)+2) (E:=(a q:ℤ)) hP (by omega) h'
  obtain ⟨_,h₄⟩ := h₃.resolve_left (fun h' => by have := h'.1; omega)
  apply h
  intro t
  have h₅ := h₄ t
  rw [h₂] at h₅
  exact_mod_cast h₅

theorem orbit_of_sixteen {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hk : a (p-1)=K*a (q-1)) (hl : a (p+1)=(K+2)*a q)
    (hle : K+2<2*a q) (hL : 2∣K+2) (h : ¬16∣K+2) :
    family (K+2) (a q) := by
  refine orbit_of_small_two hp hq hq₀ he hu ha hk hl hle hL ?_
  intro hc
  exact h ((hc 2).mpr (pair_mod hp hq he hq₀).2.2.2.2.2.1)

#print axioms orbit_of_small_two
#print axioms orbit_of_sixteen
end A211384Greedy
