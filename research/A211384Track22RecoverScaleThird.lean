import A211384Track22RecoverScaleCover

/-!
# Extracting a third distinct prime divisor from any sufficiently large jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.find_third (h : FirstTie n z x y) (hi : 300 ≤ i) (hl : i < n)
    (hg : 2*a (i-1) < a i) (hp : p.Prime) (hq : q.Prime) (ho : 3 ≤ q)
    (hd : p*q ∣ i) :
    ∃ r : ℕ, r.Prime ∧ r ∣ i ∧ r ≠ p ∧ r ≠ q := by
  have he := reset_large (by omega) hg
  have hh := (h.reset_support hi hl hg).2 p q hp hq
  obtain ⟨b,hb⟩ := hd
  have ha : 1 < b := by
    by_contra! hm
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> simp_all
  have hv := h.reset_cover hp ho ha (by omega) (by omega) (by rwa [←hb])
  unfold cover at hv
  push Not at hv
  obtain ⟨d,hd',hd,hp',hq'⟩ := hv
  obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  refine ⟨r,hr,?_,fun hh => hp' (hh ▸ hr'),fun hh => hq' (hh ▸ hr')⟩
  rw [hb,Nat.mul_assoc]
  exact (hr'.trans hd).trans (Nat.dvd_mul_left ..)

theorem FirstTie.normal_pair (h : FirstTie n z x y) (hi : 300 ≤ i) (hl : i < n)
    (hg : 2*a (i-1) < a i) (hp : p.Prime) (hq : q.Prime) (hd : p*q ∣ i) (he : p ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ∣ i ∧ r ≠ p ∧ r ≠ q := by
  by_cases hh : 3 ≤ q
  · exact h.find_third hi hl hg hp hq hh hd
  have := hp.two_le
  have := hq.two_le
  obtain ⟨r,hr,hh,h₁,h₂⟩ := h.find_third hi hl hg hq hp (by omega) (by rwa [Nat.mul_comm])
  exact ⟨r,hr,hh,h₂,h₁⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.find_third
#print axioms A211384Rounding.LastFall.FirstTie.normal_pair
