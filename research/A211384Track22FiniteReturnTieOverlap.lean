import A211384Track22FiniteReturnTieRow
import A211384Track22Residual
import A211384Track22StepThird

/-!
# A split of prime powers between the two consecutive greedy terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The two endpoint divisibilities split completely when their quotient gap is one. -/
theorem return_tie_split (he : Q z (q-1)=Q (z-1) q+1)
    (hu : u∣a (z*(q-1))) (hv : v∣a ((z-1)*q)) :
    Nat.gcd u v ∣ a (q-1)*a q := by
  have hp := Nat.dvd_trans (Nat.gcd_dvd_left u v) hu
  have hs := Nat.dvd_trans (Nat.gcd_dvd_right u v) hv
  rw [←quot,he] at hp
  rw [←quot] at hs
  have hx := Nat.dvd_mul_right_of_dvd hp (a q)
  have hy := Nat.dvd_mul_left_of_dvd hs (a (q-1))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc] at hx
  rw [Nat.mul_left_comm] at hy
  exact (Nat.dvd_add_right hy).mp hx

/-- If both endpoints are scaled, only the uncovered part reaches the next doubling. -/
theorem return_tie_scaled (he : Q z (q-1)=Q (z-1) q+1)
    (hu : u∣a (z*(q-1))) (hv : v∣a (2*(q*i))) (hi : i∣z-1)
    (hz : 1<z) (hq : 1<q) :
    Nat.gcd u v ∣ Q 2 (q*i)*(a (q-1)*a q) := by
  have hp := Nat.pos_of_dvd_of_pos hi (by omega : 0<z-1)
  obtain ⟨d,hd⟩ := hi
  let f := Q d (q*i)
  have hf : Q (z-1) q = f*Q i q := by
    unfold f
    rw [hd,Nat.mul_comm i d,Nat.mul_comm q i,q_mul hp (by omega)]
  have hf' : v∣Q 2 (q*i)*(Q (z-1) q*a q) := by
    rw [hf,Nat.mul_assoc f,quot,Nat.mul_comm i q,Nat.mul_left_comm,quot]
    exact Nat.dvd_mul_left_of_dvd hv f
  have hx := Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left u v) hu) (Q 2 (q*i)*a q)
  have hy := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right u v) hf') (a (q-1))
  rw [←quot,he,Nat.add_mul,Nat.one_mul,Nat.add_mul,
    show Q (z-1) q*a (q-1)*(Q 2 (q*i)*a q)=a (q-1)*(Q 2 (q*i)*(Q (z-1) q*a q)) by ac_rfl,
    show a (q-1)*(Q 2 (q*i)*a q)=Q 2 (q*i)*(a (q-1)*a q) by ac_rfl] at hx
  exact (Nat.dvd_add_right hy).mp hx

end A211384Rounding
#print axioms A211384Rounding.return_tie_split
#print axioms A211384Rounding.return_tie_scaled
