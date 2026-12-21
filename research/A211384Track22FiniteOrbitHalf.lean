import A211384Track22FiniteOrbitDescent
import A211384Track22FiniteCofaceSlowBound

/-!
# Charging the half-index only for primes at actual jump indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_half_floor (hx : 0<x) (he : x≤2*y) :
    modulus x≤a y^x.primeFactors.card := by
  have hh : modulus x∣∏ r∈x.primeFactors, a (x/r) := by
    by_contra! hm
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hm
    have hp := hr.large
    have hi : x/r=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
    have hm : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    rw [←hi] at hv
    exact hv (Finset.dvd_prod_of_mem (fun r=>a (x/r)) hm)
  have ht : ∀ r∈x.primeFactors, 0<x/r ∧ x/r≤y := by
    intro r hr
    obtain ⟨hr,hv,_⟩ := Nat.mem_primeFactors.mp hr
    have hl := Nat.mul_div_cancel' hv
    have := Nat.mul_le_mul_right (x/r) hr.two_le
    exact ⟨Nat.pos_of_mul_pos_left (by omega : 0<r*(x/r)),by omega⟩
  apply Nat.le_trans (Nat.le_of_dvd (Finset.prod_pos fun r hr=>positive (ht r hr).1) hh)
  apply Nat.le_trans (Finset.prod_le_prod' (fun r hr=>term_mono (ht r hr).2))
  rw [Finset.prod_const]

def OrbitCount (w k : Nat) :=
  ∀ x, w<x → x≤3*w → x.primeFactors.card≤k

theorem orbit_half (hw : 1<w) (hx : x≤2*w) (hc : OrbitCount w k) :
    a x≤a w^(k+3) := by
  have hy := positive (by omega : 0<w)
  by_cases hl : x≤w
  · exact le_trans (term_mono hl) (Nat.le_self_pow (by omega) _)
  have h₁ := face_window_fee (b:=a w^k) (by omega) (by omega : w≤x)
    (fun d hd he=>le_trans (orbit_half_floor (by omega) (by omega))
      (Nat.pow_le_pow_right hy (hc d hd (by omega))))
  have h₃ := above hw
  have h₄ : (x-w)*a w^k≤a w*a w^k := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.pow_add,Nat.mul_comm (a w^k)]
  have h₅ : a w*2≤a w^3 := by
    rw [show (3:Nat)=1+2 by decide,Nat.pow_add,Nat.pow_one]
    exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow (by decide) _))
  have h₆ := Nat.le_mul_of_pos_right (a w) (Nat.pow_pos (n:=k) hy)
  exact le_trans h₁ (le_trans (by rw [Nat.mul_right_comm];omega : _≤a w*2*a w^k)
    (Nat.mul_le_mul_right _ h₅))

end A211384Rounding
#print axioms A211384Rounding.orbit_half_floor
#print axioms A211384Rounding.orbit_half
