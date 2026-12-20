import A211384Track22FiniteGreedyOriginDampedWitness

/-!
# Discounting the second multiplier one level further
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {B : Nat}

def originUpperScaled (p q z B u : Nat) := residual (cofaceAsk q p z u) (B^(u.log2+2))
def originUpperDamped (p q z B i : Nat) := i.divisors.lcm (originUpperScaled p q z B)

theorem origin_upper_identity (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) (hd : i∣z) :
    cofaceAsk q p z i=residual (a (q*p*i)) (a (q*z)) := by
  have hv : ∀ v,cofaceAsk q p z i∣v ↔ residual (a (q*p*i)) (a (q*z))∣v := by
    intro v
    rw [coface_ask_spec hq hp hz hi hd,residual_spec (positive (Nat.mul_pos (Nat.mul_pos hq hp) hi))]
  exact Nat.dvd_antisymm ((hv _).mpr (Nat.dvd_refl _)) ((hv _).mp (Nat.dvd_refl _))

theorem origin_upper_active (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) (hd : i∣z) :
    0<cofaceAsk q p z i := by
  rw [origin_upper_identity hp hq hz hi hd]
  exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos (Nat.mul_pos hq hp) hi))

theorem origin_upper_damped_div (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) (hd : i∣z) :
    originUpperDamped p q z B i ∣ cofaceAsk q p z i := by
  apply Finset.lcm_dvd
  intro u hu
  have ht := (Nat.mem_divisors.mp hu).1
  apply Nat.dvd_trans (residual_dvd ..)
  rw [coface_ask_spec hq hp hz (Nat.pos_of_dvd_of_pos ht hi) (Nat.dvd_trans ht hd)]
  exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ ht))
    ((coface_ask_spec hq hp hz hi hd).mp (Nat.dvd_refl _))

theorem origin_upper_damped_all (hp : 1<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z) :
    0<l.lcm (originUpperDamped p q z B) ∧ l.lcm (originUpperDamped p q z B)∣faceNext p q z l := by
  have hh : l.lcm (originUpperDamped p q z B)∣faceNext p q z l := by
    apply Finset.lcm_mono_fun
    intro i hi
    have hv := ((prime_rows_iff hz).mp (hl hi)).1
    exact origin_upper_damped_div (Nat.zero_lt_of_lt hp) hq hz hv.1 hv.2.2
  exact ⟨Nat.pos_of_dvd_of_pos hh (face_new_pos hp hq hz hl),hh⟩

theorem origin_upper_scaled_value (hp : 0<p) (hq : 0<q) (hz : 0<z) (hb : 0<B)
    (hu : 0<u) (hd : u∣z) (t : Nat) :
    (originUpperScaled p q z B u).factorization t = (a (q*p*u)).factorization t -
      (a (q*z)).factorization t - (u.log2+2)*B.factorization t := by
  rw [originUpperScaled,joint_value_residual (origin_upper_active hp hq hz hu hd) (Nat.pow_pos hb),
    origin_upper_identity hp hq hz hu hd,
    joint_value_residual (positive (Nat.mul_pos (Nat.mul_pos hq hp) hu)) (positive (Nat.mul_pos hq hz)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

end A211384Rounding
#print axioms A211384Rounding.origin_upper_damped_all
#print axioms A211384Rounding.origin_upper_scaled_value
