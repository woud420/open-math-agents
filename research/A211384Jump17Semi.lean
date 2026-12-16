import A211384Jump17Greedy
import A211384ShortSquareDivisor
import A211384EdgeSemiReset
import A211384GrowthTripleSmooth

/-!
# A quadratic test for the earlier shortened interval
The comparison at 2p(q-1) uses a(q-1) rather than a(q). Prime q lets
us recover the latter with a loss of only one.
-/

namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {n p q x y z t L H C b c m N : ℕ}

theorem short_quadratic (hf : First (p*q)) (hp : p.Prime) (hq : 601≤q)
    (hl : 2*(p*q)≤N) (he : ¬Earlier N) :
    (2*p)^2 * a (q-1)<2*a (p*q) := by
  have h₀ : 2*p*(q-1)<2*(p*q) := by
    rw [mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos) (by decide)
  have h₁ := even_square (show 600 ≤ q-1 by omega) hp.two_le
    (fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)) (h₀.le.trans hl) he
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (pos _ (show 0<q-1 by omega))
  rw [←mult_eq] at h₂
  have h₃ : 2*p*(q-1) ≤ 2*(p*q)-2 := by
    rw [mul_assoc 2] at *
    omega
  exact h₂.trans ((increasing.monotone h₃).trans_lt hf.short)

theorem First.semi (hf : First (p*q)) (hp : p.Prime) (hq : q.Prime)
    (hpq : p≤q) (hl : 2*(p*q)≤N) (he : ¬Earlier N) :
    59≤p ∧ (a (p*q)=M (p*q) → 79≤p) := by
  have hq' : 601≤q := by
    by_contra! hq'
    have := Nat.mul_le_mul (hpq.trans hq'.le) hq'.le
    have := hf.large
    omega
  have h := short_quadratic hf hp hq' hl he
  have h₀ := OMA.A211384.prime_increment q (by omega) hq
  have h₁ : q-1≤a (q-1) := increasing.id_le _
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos))
    ((semi_upper hp hq).trans (Nat.lcm_dvd_mul ..))
  have h₃ : a (p*q)≤2*(a p*a q) := by
    rcases hf.jump.2 with hh|hh <;> omega
  constructor
  · by_contra! h₄
    have hv : 601*(4*a p)≤600*(2*p)^2 := by
      rw [←table_eq p hp.pos (by omega)]
      exact (by decide +kernel : ∀ i : Fin 59, i.val.Prime →
        601*(4*table5 i.val)≤600*(2*i.val)^2) ⟨p,h₄⟩ hp
    have hu : 4*a p*a q≤(2*p)^2*a (q-1) := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<600)
      calc
        _ = 4*a p*(600*a q) := by ring
        _ ≤ 4*a p*(601*a (q-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 601*(4*a p)*a (q-1) := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ hv).trans_eq (by ring)
    rw [mul_assoc 4] at hu
    omega
  intro hh
  by_contra! h₄
  have hv : 601*(2*a p)≤600*(2*p)^2 := by
    rw [←table_eq p hp.pos (by omega)]
    exact (by decide +kernel : ∀ i : Fin 79, i.val.Prime →
      601*(2*table5 i.val)≤600*(2*i.val)^2) ⟨p,h₄⟩ hp
  have hu : 2*a p*a q≤(2*p)^2*a (q-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<600)
    calc
      _ = 2*a p*(600*a q) := by ring
      _ ≤ 2*a p*(601*a (q-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 601*(2*a p)*a (q-1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hv).trans_eq (by ring)
  rw [mul_assoc 2] at hu
  omega

end A211384Jump17
#print axioms A211384Jump17.short_quadratic
#print axioms A211384Jump17.First.semi
