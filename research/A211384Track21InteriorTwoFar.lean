import A211384Track21InteriorTwo
import A211384Track21InteriorChain
import A211384Track21InteriorPower

/-!
# Lower bounds on the reduced and unrestricted aligned gaps
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

theorem interior_far_two (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2< l) (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) :
    2500000< d := by
  have hd := (reduced_width h he ht ho (fun _ _ hh => hh)).1
  have h₀ := interior_four h he ht ho hl
  have h₁ := interior_binary_constant h he ht ho hl (show 2*2∣l from h₀)
  by_contra! hh
  exact (strict_two_twice (by omega) hh).ne h₁.symm

theorem mixed_far_two (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2^j*c=l) (hj : 2≤j) (hc : 2≤c) (ho : ¬2∣c) :
    2500000< q-p := by
  have hd := (long_gap h he).1
  have h₀ : 4∣l := by rw [←hl];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _
  have hc' : 2*2^(j-1)*c=l := by rw [←pow_succ',Nat.sub_add_cancel (by omega),hl]
  have hh : 2∣2^(j-1) := dvd_pow_self _ (by omega)
  have h₁ := mixed_constant h he h₀ hc ho hc' hh
  by_contra! hh
  exact (strict_two_twice (by omega) hh).ne h₁.symm

end A211384Track20
#print axioms A211384Track20.interior_far_two
#print axioms A211384Track20.mixed_far_two
