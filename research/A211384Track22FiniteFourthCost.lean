import A211384Track22FiniteFourthRate
import A211384Track22FiniteRungEight

/-!
# Removing the common lower endpoints from a full deletion product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rootPayment (r w x s : Nat) := if s=r then 1 else a (w*(x/s))

def rootCost (r w x s : Nat) := if s=r then a (w*x) else Q r (w*(x/s))

theorem rootCost_eq (hr : IsPrime r) (_hx : 0<x)
    (hs : s∈(r*x).primeFactors) :
    rootCost r w x s * rootPayment r w x s=a (w*(r*x/s)) := by
  have hp := hr.large
  obtain ⟨hs',hd,_⟩ := Nat.mem_primeFactors.mp hs
  unfold rootCost rootPayment
  by_cases he : s=r
  · subst s
    simp [Nat.mul_div_cancel_left _ (by omega : 0<r)]
  have hh := (prime_iff.mpr hs').coprime_of_not_dvd
    (fun h=>he ((hr.factors s h).resolve_left (Nat.ne_of_gt hs'.one_lt)))
  have hv := hh.dvd_of_dvd_mul_left hd
  rw [if_neg he,if_neg he,quot,Nat.mul_div_assoc _ hv,Nat.mul_left_comm]

theorem rootCost_cover (hr : IsPrime r) (hx : 0<x) (w : Nat) :
    RungCover (r*x) w (∏ s∈(r*x).primeFactors,rootCost r w x s) := by
  have hp := hr.large
  have hz := Nat.mul_pos (by omega : 0<r) hx
  have ha : r∈(r*x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,Nat.dvd_mul_right ..,hz.ne'⟩
  rw [←Finset.mul_prod_erase _ _ ha,show rootCost r w x r=a (w*x) by simp [rootCost]]
  intro s i hs hi
  have hh := hs.large
  by_cases he : s=r
  · subst s
    rw [←Nat.mul_left_cancel (by omega : 0<r) hi]
    exact Nat.dvd_mul_right ..
  have hb : s∈(r*x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hs,⟨i,hi⟩,hz.ne'⟩
  have hv := (hs.coprime_of_not_dvd (fun h=>he ((hr.factors s h).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show s∣r*x from ⟨i,hi⟩)
  have hu := rootCost_eq (w:=w) hr hx hb
  rw [hi, Nat.mul_div_cancel_left _ (by omega : 0<s)] at hu
  rw [←hu,Nat.mul_comm]
  exact Nat.mul_dvd_mul (by rw [rootPayment,if_neg he]
                            exact divides (Nat.mul_dvd_mul_left w (Nat.div_dvd_of_dvd hv)))
    (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨he,hb⟩))

end A211384Rounding
#print axioms A211384Rounding.rootCost_eq
#print axioms A211384Rounding.rootCost_cover
