import A211384Track22FinitePackChain
import A211384Track22Bridge

/-!
# How the reset at the base removes an extra factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def packTerms (q z : Nat) := ∏ r ∈ z.primeFactors, Q (z/r) q

theorem pack_terms_include (hz : 0<z) (hr : IsPrime r) (he : z=r*x) :
    a (q*x)∣packTerms q z*a q := by
  have ht : r∈z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨x,he⟩,by omega⟩
  have hi := Finset.dvd_prod_of_mem (fun r=>Q (z/r) q) ht
  have hh := Nat.mul_dvd_mul_right hi (a q)
  rw [quot,show z/r=x by rw [he,Nat.mul_div_cancel_left _ (by have := hr.large;omega)],
    Nat.mul_comm x q] at hh
  exact hh

theorem pack_terms_dvd (hz : 0<z) (hq : IsPrime q) (ha : a z=modulus z)
    (hb : a (q*z)=modulus (q*z)) : Q z q∣packTerms q z := by
  have hp := positive (by have := hq.large;omega : 0<q)
  apply Nat.dvd_of_mul_dvd_mul_right hp
  rw [quot,Nat.mul_comm z q,hb]
  apply Classical.byContradiction
  intro hh
  obtain ⟨r,y,hr,he,hu⟩ := missing_modulus hh
  apply hu
  by_cases hi : r=q
  · subst r
    rw [←Nat.mul_left_cancel (by have := hq.large;omega : 0<q) he,ha]
    apply Classical.byContradiction
    intro hn
    obtain ⟨p,x,ht,hx,hd⟩ := missing_modulus hn
    exact hd (Nat.dvd_trans (divides (Nat.dvd_mul_left x q)) (pack_terms_include hz ht hx))
  have hd := (hr.coprime_of_not_dvd (fun hd => hi
    ((hq.factors r hd).resolve_left (by have := hr.large;omega)))).dvd_of_dvd_mul_left
      (show r∣q*z from ⟨y,he⟩)
  obtain ⟨x,hx⟩ := hd
  rw [hx,Nat.mul_left_comm] at he
  rw [←Nat.mul_left_cancel (by have := hr.large;omega : 0<r) he]
  exact pack_terms_include hz hr hx

end A211384Rounding
#print axioms A211384Rounding.pack_terms_include
#print axioms A211384Rounding.pack_terms_dvd
