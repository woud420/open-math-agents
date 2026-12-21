import A211384Track22FiniteJointLossOrbitFullSort

/-!
# The sixth quotient in the seven-prime bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointFull.cost (o : JointFull z p r s t u v w)
    (hx : 0<x) (hd : z=p*(r*(s*(t*(u*(v*(w*x)))))))
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z)) :
    a (2*z)≤SpanDoubleCost p (r*(s*(t*(u*(v*(w*x)))))) (s*(t*(u*(v*(w*x)))))
      (r*(t*(u*(v*(w*x))))) (r*(s*(u*(v*(w*x))))) (r*(s*(t*(v*(w*x)))))*
      Q p (2*(r*(s*(t*(u*(w*x))))))*
      Q p (2*(r*(s*(t*(u*(v*x)))))) := by
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have hw₀ := o.hw
  let W := r*(s*(t*(u*(v*(w*x)))))
  have hw : 0<W := by unfold W; repeat' first | apply Nat.mul_pos | omega
  have hz := o.pos
  have he : z=p*W := hd
  have h₀ : 1<z := by have := Nat.le_mul_of_pos_right p hw;omega
  let i := s*(t*(u*(v*(w*x))))
  let j := r*(t*(u*(v*(w*x))))
  let k := r*(s*(u*(v*(w*x))))
  let l := r*(s*(t*(v*(w*x))))
  let b := r*(s*(t*(u*(w*x))))
  let B := r*(s*(t*(u*(v*x))))
  let C := Q p (2*i)*Q p (2*j)*Q p (2*k)*Q p (2*l)*Q p (2*b)*Q p (2*B)
  have hc : ∀ y d, IsPrime d → d≠p → W=d*y → Q p (2*y)∣C := by
    intro y d hd' hn hy
    have h' := hd'.large
    have hf := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hd',
      (show d∣z by rw [he,hy];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _),hz.ne'⟩
    rw [o.hset] at hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with h|h|h|h|h|h|h
    · exact False.elim (hn h)
    · rw [h] at hy
      have hb : y=i := by
        apply Nat.mul_left_cancel (by omega : 0<r)
        rw [←hy]
      rw [hb]
      unfold C
      repeat' apply Nat.dvd_mul_right_of_dvd
      exact dvd_refl _
    · rw [h] at hy
      have hb : y=j := by
        apply Nat.mul_left_cancel (by omega : 0<s)
        rw [←hy]
        unfold W j
        ac_rfl
      rw [hb]
      unfold C
      repeat' first | exact Nat.dvd_mul_left .. | apply Nat.dvd_mul_right_of_dvd
    · rw [h] at hy
      have hb : y=k := by
        apply Nat.mul_left_cancel (by omega : 0<t)
        rw [←hy]
        unfold W k
        ac_rfl
      rw [hb]
      unfold C
      repeat' first | exact Nat.dvd_mul_left .. | apply Nat.dvd_mul_right_of_dvd
    · rw [h] at hy
      have hb : y=l := by
        apply Nat.mul_left_cancel (by omega : 0<u)
        rw [←hy]
        unfold W l
        ac_rfl
      rw [hb]
      unfold C
      repeat' first | exact Nat.dvd_mul_left .. | apply Nat.dvd_mul_right_of_dvd
    · rw [h] at hy
      have hb : y=b := by
        apply Nat.mul_left_cancel (by omega : 0<v)
        rw [←hy]
        unfold W b
        ac_rfl
      rw [hb]
      unfold C
      exact dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
    · rw [h] at hy
      have hb : y=B := by
        apply Nat.mul_left_cancel (by omega : 0<w)
        rw [←hy]
        unfold W B
        ac_rfl
      rw [hb]
      unfold C
      exact Nat.dvd_mul_left ..
  have hu' : ∀ d x, IsPrime d → z=d*x → a (2*x)∣C*a (2*W) := by
    intro d y hd' hy
    rw [he] at hy
    by_cases hn : d=p
    · subst d
      rw [←Nat.mul_left_cancel (by omega : 0<p) hy]
      exact Nat.dvd_mul_left ..
    have htp := hd'.coprime_of_not_dvd fun hb=>hn
      (((joint_orbit_factor o.fp).prime.factors d hb).resolve_left (by have := hd'.large;omega))
    obtain ⟨i,hi⟩ := htp.dvd_of_dvd_mul_left (show d∣p*W from ⟨y,hy⟩)
    rw [hi,Nat.mul_left_comm p d] at hy
    rw [←Nat.mul_left_cancel (by have := hd'.large;omega : 0<d) hy,Nat.mul_left_comm 2 p,←quot]
    exact Nat.mul_dvd_mul (hc i d hd' hn hi) (divides (Nat.mul_dvd_mul_left _ ⟨d,by rw [hi,Nat.mul_comm]⟩))
  have hh := end_cover_dvd twoPrime h₀ hu'
  rw [multiplier,multiplier,ha,hm,Nat.div_self (modulus_pos _),
    Nat.div_self (modulus_pos _),Nat.one_mul,←ha] at hh
  have hp' : 0<C*a (2*W) := by
    unfold C i j k l b B W
    repeat' first | apply Nat.mul_pos | apply q_pos | apply positive | omega
  apply le_trans (Nat.le_of_dvd hp' hh)
  unfold C i j k l b B W SpanDoubleCost
  exact le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.JointFull.cost
