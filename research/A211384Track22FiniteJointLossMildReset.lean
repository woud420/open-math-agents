import A211384Track22FiniteJointLossMildBumpThirteen

/-!
# Six-row product inequality for an arbitrary reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_reset_six (hp : IsPrime p) (hx : 0<x)
    (ha : a (p*x)=modulus (p*x))
    (hr : r∣x) (hs : s∣x) (ht : t∣x) (hu : u∣x) (hv : v∣x)
    (he : ∀ b, IsPrime b → b∣x → b≠p → b=r ∨ b=s ∨ b=t ∨ b=u ∨ b=v) :
    a (p*x)*(a (x/r)*a (x/s)*a (x/t)*a (x/u)*a (x/v))≤
    a (p*(x/r))*a (p*(x/s))*a (p*(x/t))*a (p*(x/u))*a (p*(x/v))*a x := by
  have hd : Q p x∣Q p (x/r)*Q p (x/s)*Q p (x/t)*Q p (x/u)*Q p (x/v) := by
    rw [reset_quotient ha]
    by_contra hb
    obtain ⟨b,y,hb,hn,hy,hc⟩ := factor_missing hp hx hb
    have hh := he b hb ⟨y,hy⟩ hn
    rw [show y=x/b by rw [hy,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hb.large)]] at hc
    apply hc
    apply dvd_trans (residual_dvd ..)
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · exact dvd_trans (dvd_trans (dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
        (Nat.dvd_mul_right ..)) (Nat.dvd_mul_right ..)
    · exact dvd_trans (dvd_trans (dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))
        (Nat.dvd_mul_right ..)) (Nat.dvd_mul_right ..)
    · exact dvd_trans (dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)) (Nat.dvd_mul_right ..)
    · exact dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  have h {r : Nat} (hr : r∣x) : 0<Q p (x/r) :=
    q_pos (Nat.zero_lt_of_lt hp.large)
      (Nat.div_pos (Nat.le_of_dvd hx hr) (Nat.pos_of_dvd_of_pos hr hx))
  have hh := Nat.le_of_dvd (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (h hr) (h hs)) (h ht)) (h hu)) (h hv)) hd
  rw [←quot p x,←quot p (x/r),←quot p (x/s),←quot p (x/t),←quot p (x/u),←quot p (x/v)]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
  exact le_of_eq (by ac_rfl)

theorem joint_reset_five (he : (5*x).primeFactors={5,7,11,13,17,19}) (hx : 0<x)
    (hm : a (5*x)=modulus (5*x)) :
    a (5*x)*(a (x/7)*a (x/11)*a (x/13)*a (x/17)*a (x/19))≤
      a (5*(x/7))*a (5*(x/11))*a (5*(x/13))*a (5*(x/17))*a (5*(x/19))*a x := by
  have o : JointOrbit (5*x) 5 7 11 13 17 19 := by
    constructor <;> first | exact he | rw [he];decide | decide
  obtain ⟨hr,hs,ht,hu,hv⟩ := o.mild_fold_rows hx
  apply joint_reset_six (prime_iff.mpr (by decide)) hx hm hr.dvd hs.dvd ht.dvd hu.dvd hv.dvd
  intro b hb hd hn
  have hh := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hb,Nat.dvd_mul_left_of_dvd hd 5,by omega⟩
  rw [he] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_reset_six
#print axioms A211384Rounding.joint_reset_five
