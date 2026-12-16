import A211384APThreeSample
import A211384DilationGrid47

/-!
# A doubling bound before the first exceptional step
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

namespace Three
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
variable {m n t N : ℕ}

theorem double_gap (ht : 20 ≤ t) (hp : t.Prime) (hr : t%3=2)
    (hs : mult 2 (t-1) = mult 2 t) (hn : 2*t<N) (he : ¬Earlier N) :
    6 ≤ mult 2 t := by
  have h₀ := scale_constant_dvd (by omega) hp hs
  rw [show a 2=3 by decide] at h₀
  have h₁ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₂ := increasing (show 2*t-1<2*t by omega)
  have h₃ : a (2*t) = a (2*(t-1)) + mult 2 t := by
    rw [mult_eq 2 t,mult_eq 2 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,
      mul_add,mul_one]
  have h₄ : a (2*t)≠a (2*t-1)+1 := by
    intro h
    apply he
    refine ⟨2*t,hn,by omega,?_,by omega,by omega,h⟩
    intro hq
    rcases (Nat.dvd_prime hq).mp (dvd_mul_right 2 t) with h|h <;> omega
  have h₅ : a (2*t-1)≠a (2*(t-1))+1 := by
    intro h
    apply he
    refine ⟨2*t-1,by omega,by omega,?_,by omega,by omega,?_⟩
    · intro hq
      rcases (Nat.dvd_prime hq).mp (show 3∣2*t-1 by omega) with h|h <;> omega
    rw [show 2*t-1-1=2*(t-1) by omega,h]
  omega

theorem double_growth (hm : 2^127 ≤ m) (hb : 12*m≤5*n)
    (hn : n≤N) (he : ¬Earlier N) :
    6*a m < a n := by
  by_contra! hx
  obtain ⟨t,hp,hr,hl,hu,hs⟩ := sample (d:=2) (by decide) (by decide) hm hb hx
  have h₀ := double_gap (by norm_num at hm;omega) hp hr (hs 2 (by decide) le_rfl)
    (hu.trans_le hn) he
  have h₁ := Nat.mul_le_mul_right (a t) h₀
  rw [←mult_eq] at h₁
  have := increasing hl
  have := increasing hu
  omega

theorem triple_growth (hm : 2^127 ≤ m) (hn : 3*m≤N) (he : ¬Earlier N) :
    7 ≤ mult 3 m := by
  have h₀ := double_growth hm (by omega) hn he
  rw [mult_eq 3 m] at h₀
  exact Nat.lt_of_mul_lt_mul_right h₀

end Three

end A211384AP
#print axioms A211384AP.Three.double_gap
#print axioms A211384AP.Three.double_growth
#print axioms A211384AP.Three.triple_growth
