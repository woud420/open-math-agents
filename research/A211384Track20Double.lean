import A211384Track20Interior

/-!
# Ruling out a prime immediately before the doubled base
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
variable {K F A : ℕ}

theorem double_interior (hr : 2≤r) (hd : 26≤d)
    (hf : F=mult r (2*d)) (ha : A=mult 2 (d-1))
    (hk : K=mult (r*2) d)
    (he : a (r*2*d)=a (r*2*(d-1))+K)
    (hy : K≤a (d-1))
    (hw : a (r*(2*d)) = a (r*(2*d-1))+F)
    (hm : ¬Bad (2*d)) (hu : a d=a (d-1)+1) :
    A^2+A≤a (2*d-1)-a (2*(d-1)) ∧
    A^2+A≤ M (2*d-1) ∧ ¬(2*d-1).Prime := by
  have h₀ := (interior hr (by decide) hd hf ha hk he hy hw hm hu).2.2.2.2
  have h₁ := greedy (2*d-1) (by omega)
  rw [show 2*d-1-1=2*(d-1) by omega] at h₁
  refine ⟨h₀,h₀.trans h₁,?_⟩
  intro h
  have h₂ := OMA.A211384.prime_increment _ (by omega : 3≤2*d-1) h
  rw [show 2*d-1-1=2*(d-1) by omega] at h₂
  have h₃ := mult_lower (show 0<d-1 by omega) 2
  omega

theorem no_double (hr : 2≤r) (hd : 26≤d)
    (hk : K=mult (r*2) d) (he : a (r*2*d)=a (r*2*(d-1))+K)
    (hy : K≤a (d-1)) (hu : a d=a (d-1)+1)
    (hp : (2*d-1).Prime) :
    a (r*(2*d))≠a (r*(2*d-1))+mult r (2*d) := by
  intro hw
  have h₀ := OMA.A211384.prime_increment _ (by omega : 3≤2*d-1) hp
  rw [show 2*d-1-1=2*(d-1) by omega] at h₀
  have h₁ : ¬Bad (2*d) := by
    intro hb
    have h₂ := hb.2.2.2.2
    have h₃ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
    have h₄ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (d-1)))
    omega
  exact (double_interior hr hd rfl rfl hk he hy hw h₁ hu).2.2 hp

end A211384Track20
#print axioms A211384Track20.double_interior
#print axioms A211384Track20.no_double
