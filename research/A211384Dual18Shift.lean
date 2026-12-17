import A211384Dual18Window
import A211384GrowthTripleHigh

/-!
# A consequence for highly unequal factors
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {z : ℕ}

theorem small_shift (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (hp₁ : p≤256) (hq₀ : 12000≤q) (hq₁ : q≤2500000) (hr₀ : 136≤r)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r))
    (hu : mult 2 (p*q)≤6) (hw : mult 2 (q*r)≤6)
    (hk : 2 * M (p*q*r) ∣ twicePairs p q r) :
    ∃ x y z, Window p q r 2 x y z ∧ 2*y≤3*r ∧ ¬Balanced x y z := by
  obtain ⟨x,y,z,h₀,h₁⟩ := two_shift hp hq hp₀ (by omega) hr₀
  refine ⟨x,y,z,h₀,h₁,?_⟩
  intro hb
  have h₂ := shifted hp hq hr h₀ (by omega) hv ha hk hb
  have h₃ : g3 (2*p) (2*q) (2*r) ≤ a (2*p) :=
    Nat.le_of_dvd (pos _ (Nat.mul_pos (by decide) hp.pos))
      ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
  have h₄ : 2*6*6*a 512 < 2*(2^36) := by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hw)
    (h₃.trans (increasing.monotone (show 2*p≤512 by omega)))
  have h₆ := wide_seed hq₀ hq₁
  omega

end A211384Dual18
#print axioms A211384Dual18.small_shift
