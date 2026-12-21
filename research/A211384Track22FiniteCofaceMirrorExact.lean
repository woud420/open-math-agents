import A211384Track22FiniteCofaceMirrorDelta

/-!
# Testing the quotient gcd only after cancelling the preceding gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def mirrorExact (p z r s : Nat) :=
  let x := Nat.gcd (z/r) (z/s)
  riseNum p p x*(residual (G r s (p*(p*x))) (G r s (p*x))*Nat.lcm (lossDiv p r x) (lossDiv p s x))

theorem mirror_exact_gcd (hp : IsPrime p) (hr : r∈tailFront p z)
    (hs : s∈tailFront p z) (hne : r≠s) :
    Nat.gcd (riseNum p p (z/r)) (mirrorGain p z s)∣mirrorExact p z r s := by
  let x := Nat.gcd (z/r) (z/s)
  have hz : z=r*s*x := (mirror_intersection hp hr hs hne).2.2
  have hx : 0<x := Nat.gcd_pos_of_pos_left _ (joint_index (Finset.mem_filter.mp hr).1).1
  have hr' := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.pos
  have hs' := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hs).1).1.pos
  have hi : z/r=s*x := by rw [hz,Nat.mul_assoc,Nat.mul_div_cancel_left _ hr']
  have hj : z/s=r*x := by rw [hz,Nat.mul_comm r s,Nat.mul_assoc,Nat.mul_div_cancel_left _ hs']
  have ha : mirrorGain p z s∣riseNum p p (z/s) := residual_dvd ..
  have hh := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_right (riseNum p p (z/r)) _) ha)
    (Nat.gcd_dvd_left (riseNum p p (z/r)) (mirrorGain p z s))
  apply Nat.dvd_trans hh
  change Nat.gcd _ _∣riseNum p p x*(residual (G r s (p*(p*x))) (G r s (p*x))*Nat.lcm (lossDiv p r x) (lossDiv p s x))
  rw [hj,hi]
  have hp' := Nat.zero_lt_of_lt hp.large
  exact Nat.dvd_trans (mirror_common_exchange hp' hr' hs' hx)
    (Nat.mul_dvd_mul_left _ (mirror_exchange_bound hp' hr' hs' hx))

theorem mirror_exact_route (hp : IsPrime p) (hl : l⊆tailFront p z) (hr : r∈l)
    (hd : 0<d) (hh : ∀ s∈l,s≠r → mirrorExact p z r s∣d) :
    mirrorRefund p z r l∣G p r (p*(z/r))^2*d := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx := (joint_index (Finset.mem_filter.mp (hl hr)).1).1
  have ha := mirror_lcm_gcd (l:=l.erase r) (rise_num_pos hp' hp' hx) hd
    (fun _ hs=>mirror_gain_pos hp' (hl (Finset.mem_erase.mp hs).2)) (fun s hs=>by
      obtain ⟨hne,hs'⟩ := Finset.mem_erase.mp hs
      exact Nat.dvd_trans (mirror_exact_gcd hp (hl hr) (hl hs') hne.symm) (hh s hs' hne))
  have hv := Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hl hr)).1
  have hu := mirror_side_gcd hp' hv.1.pos hx
  rw [Nat.mul_div_cancel' hv.2.1] at hu
  refine Nat.dvd_trans ?_ (Nat.mul_dvd_mul hu ha)
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_left ..)) (Nat.gcd_dvd_right ..)

end A211384Rounding
#print axioms A211384Rounding.mirror_exact_gcd
#print axioms A211384Rounding.mirror_exact_route
