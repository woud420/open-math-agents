import A211384Track20BitQuotient

/-!
# A common divisor at q and twice q for every odd prime in a bad index
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem paired_terms (hu : Bad n) (hs : a (n-1)=2^k) (hk : k.Prime)
    (he : 2∣n) (hq : q.Prime) (hq' : q≠2) (hd : q∣n) :
    2*k∣a q-1 ∧ 6*k∣a (2*q)-3 := by
  have hn : 4≤n := by by_contra! h;exact bounded _ (by omega) hu
  have ho := (even_shape hn he hu.2.2.2.2 Nat.prime_two hs).2.1
  have h₁ := term_dvd hd
  rw [hu.2.2.2.2,hs] at h₁
  have h₂ : ¬2∣q := fun h => hq' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have h₃ := odd_prime_mod hq h₂
  have h₄ := Nat.prime_two.coprime_iff_not_dvd.mpr h₂
  have h₅ := h₄.symm.mul_dvd_of_dvd_of_dvd hd he
  have h₆ := (even_quotient hu hs hk (by decide) (dvd_refl _) hq.one_lt h₅).1
  refine ⟨odd_part hk ho h₁ (by omega),?_⟩
  rw [mul_comm 2 q,mult_eq,show a 2=3 by decide]
  have h₇ := mult_lower (by decide : 0<2) q
  have h₈ := hq.two_le
  rw [show mult q 2*3-3=(mult q 2-1)*3 by omega,show 6*k=2*k*3 by omega]
  exact Nat.mul_dvd_mul h₆ (dvd_refl _)

def bitGcd (u v : ℕ) := (u-1).gcd (v-3)
def bitResidue (w : ℕ) := w / w.gcd (Nat.factorial 10)

theorem bitResidue_lower (hu : Bad n) (hs : a (n-1)=2^k) (hk : k.Prime)
    (he : 2∣n) (hq : q.Prime) (hq' : q≠2) (hd : q∣n) :
    2048≤bitResidue (bitGcd (a q) (a (2*q))) := by
  have h₀ := bit_floor hu hs
  obtain ⟨h₁,h₂⟩ := paired_terms hu hs hk he hq hq' hd
  let w := bitGcd (a q) (a (2*q))
  have h₃ : k∣w := Nat.dvd_gcd ((dvd_mul_left ..).trans h₁) ((dvd_mul_left ..).trans h₂)
  have h₄ : 0<w := Nat.gcd_pos_of_pos_left _ (by
    have h := increasing (show 1<q from hq.one_lt)
    rw [show a 1=1 by decide] at h
    omega)
  have h₅ := Nat.gcd_dvd_left w (Nat.factorial 10)
  have h₆ : k.Coprime (w.gcd (Nat.factorial 10)) :=
    (hk.coprime_iff_not_dvd.mpr (by rw [hk.dvd_factorial];omega :
      ¬k∣Nat.factorial 10)).of_dvd_right (Nat.gcd_dvd_right ..)
  have h₇ := Nat.mul_div_cancel' h₅
  have h₈ : k∣bitResidue w := h₆.dvd_of_dvd_mul_left (h₇.symm ▸ h₃)
  apply h₀.trans (Nat.le_of_dvd _ h₈)
  exact Nat.div_pos (Nat.le_of_dvd h₄ h₅) (Nat.gcd_pos_of_pos_left _ h₄)

end A211384Track20
#print axioms A211384Track20.paired_terms
#print axioms A211384Track20.bitResidue_lower
