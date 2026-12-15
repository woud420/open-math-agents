import A211384EdgeAvoid

/-!
# Exact quotient at the even term immediately before 3t

At U=(3t−1)/2, t prime, W=Q₂(U) is between three and seven.
Moreover W a(U)=8a(t−1)+3 or 8a(t−1)+6. If U is divisible by four this excludes
all even W.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {m r s t u N : ℕ}

theorem ratio_bounds (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hp : t.Prime)
    (hl : m<r) (hj : r<s) (hu : s<t) (hb : 3*t≤4*m-2)
    (heq : 2*u=3*t-1) :
    let W := mult 2 u
    3 ≤ W ∧ W ≤ 7 ∧
      (W*a u=8*a (t-1)+3 ∨ W*a u=8*a (t-1)+6) ∧
      (8∣3*t-1 → (W=3 ∨ W=5 ∨ W=7)) ∧
      (u.Prime → W=3 ∨ W=6) := by
  intro W
  obtain ⟨_,_,h₁,h₂⟩ := stable_prime hm ha hw ht hn he hr hs hp hl hj hu hb
  obtain ⟨h₃,h₄,_⟩ := short_gap hp (by omega) h₁ h₂
  have h₅ := increasing (show t<u by omega)
  have h₆ := increasing.monotone (show u≤2*m-1 by omega)
  have h₇ := (six_at_prime hm ha hw ht hn he hp (by omega) hb).2.1
  have h₈ := OMA.A211384.prime_increment t (by omega) hp
  rw [mult_eq 2 m,ht] at ha
  rw [←heq,mult_eq 2 u] at h₃ h₄
  change W*a u=8*a (t-1)+3 ∨ W*a u=8*a (t-1)+6 at h₃
  have h₉ : 3≤W := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a u) (show W≤2 by omega)
    have := increasing.id_le (t-1)
    omega
  have h₁₀ : W≤7 := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a u) (show 8≤W by omega)
    omega
  refine ⟨h₉,h₁₀,h₃,?_,?_⟩
  · intro h
    have hh := (show 2∣a 4 by decide).trans (term_dvd (show 4∣u by omega))
    have hnot : ¬2∣W := fun h => h₄ (Nat.mul_dvd_mul h hh)
    omega
  intro h
  have : 3∣W := prime_multiple h (by omega)
  omega

#print axioms ratio_bounds
end A211384Edge
