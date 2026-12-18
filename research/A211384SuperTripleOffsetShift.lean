import A211384SuperTripleOffsetMutual

/-!
# Surviving a dilation of the larger cofactor
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open PairWindow

def residual (x y : ℕ) := x/x.gcd y

theorem residual_iff (hx : 0<x) : residual x y∣A ↔ x∣A*y := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  constructor
  · intro h
    refine dvd_trans ?_ (Nat.mul_dvd_mul h (Nat.gcd_dvd_right x y))
    rw [residual,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  intro h
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact h

theorem residual_dvd (hx : 0<x) (ha : 0<A) (h : x∣A) (h' : y∣D) :
    residual x D ∣ residual A y := by
  rw [residual_iff hx]
  exact h.trans (((residual_iff ha).mp (dvd_refl (residual A y))).trans
    (Nat.mul_dvd_mul_left _ h'))

theorem survives (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
    ∀ z : ℕ, 0<z → 3*z≤2*n →
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ A<n/q ∧ A<residual (a (n/q)) (a z) := by
  let L := A.factorial*a A.factorial
  have hl : 0<L := Nat.mul_pos (Nat.factorial_pos _) (apos (Nat.factorial_pos _))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (uniform (C^2*L) 0 (v:=2) (u:=6) (by decide) (by decide))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3] with n hn hn' t ht hw hv z hz he
  have hi := hN (2*n) (by omega) z hz (by omega)
  rw [pow_zero,pow_zero,mul_one,one_mul,mul_assoc] at hi
  have hc := (scale_cap hn' ht hw).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _))
  by_contra! h
  have hd : M n∣L*a z := by
    apply modulus_cover
    intro q hq hq'
    have h₁ := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hq') hq.pos
    rcases le_or_gt (n/q) A with hu|hu
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (term_dvd (Nat.dvd_factorial h₁ hu)) _) _
    rw [←residual_iff (apos h₁)]
    have hg : residual (a (n/q)) (a z)∣a (n/q) := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
    exact dvd_mul_of_dvd_left
      (Nat.dvd_factorial (Nat.pos_of_dvd_of_pos hg (apos h₁)) (h q hq hq' hu)) _
  exact hi.not_ge (hc.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hl (apos hz)) hd)))

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.residual_iff
#print axioms SuperGrowth.Triple.Offset.residual_dvd
#print axioms SuperGrowth.Triple.Offset.survives
