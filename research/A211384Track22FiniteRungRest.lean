import A211384Track22FiniteRungTail

/-!
# Exact contribution left after removing any initial segment of primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungRest (p z k : Nat) :=
  z.primeFactors.filter (fun r=>p^k<r)

def RungEarly (p z k b : Nat) :=
  ∀ r∈z.primeFactors, r≤p^k → r≠p → a (p*(z/r))∣b*a z

theorem rung_rest_quot (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hb : RungEarly p z k b) :
    Q p z ∣ b*(∏ r∈rungRest p z k,Q p (z/r)) := by
  have hv := hp.large
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [quot,ha]
  by_contra! he
  obtain ⟨s,i,hs,hi,hu⟩ := missing_modulus he
  apply hu
  have hs' := hs.large
  by_cases ht : s=p
  · subst s
    rw [←Nat.mul_left_cancel (by omega : 0<p) hi]
    exact Nat.dvd_mul_left ..
  obtain ⟨j,hj⟩ := (hs.coprime_of_not_dvd (fun hd=>ht
    ((hp.factors s hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show s∣p*z from ⟨i,hi⟩)
  have hf : s∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hs,⟨j,hj⟩,by omega⟩
  have hu : z/s=j := by rw [hj,Nat.mul_div_cancel_left _ (by omega)]
  have he : i=p*(z/s) := Nat.mul_left_cancel (by omega : 0<s) (by
    rw [hu,←hi,hj,Nat.mul_left_comm])
  rw [he]
  by_cases hl : p^k<s
  · have hm := Finset.dvd_prod_of_mem (fun r=>Q p (z/r))
      (show s∈rungRest p z k from Finset.mem_filter.mpr ⟨hf,hl⟩)
    rw [←quot]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_left_of_dvd hm _)
      (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hf).2.1))
  rw [Nat.mul_right_comm]
  exact Nat.dvd_mul_right_of_dvd (hb _ hf (by omega) ht) _

theorem rung_rest_limit (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hb : RungEarly p z k b) :
    residual (Q p z) b≤∏ r∈rungRest p z k,Q p (z/r) := by
  have hv : 0<p := by have := hp.large;omega
  apply Nat.le_of_dvd (Finset.prod_pos (fun _ hr=>q_pos hv
    (tie_mass_div (Finset.mem_filter.mp hr).1).1))
  rw [residual_spec (q_pos hv hz),Nat.mul_comm]
  exact rung_rest_quot hp hz ha hb

end A211384Rounding
#print axioms A211384Rounding.rung_rest_quot
#print axioms A211384Rounding.rung_rest_limit
