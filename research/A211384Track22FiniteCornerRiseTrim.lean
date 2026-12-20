import A211384Track22FiniteCornerRiseMix
import A211384Track22FiniteCornerNetJoint

/-!
# Restrict the price of a pair to factors outside the common denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def risePart (p q z i : Nat) := residual (riseNum p q i) (riseSideCost p q z i)
def riseFloor (p q z : Nat) (l : Finset Nat) := l.lcm (risePart p q z)
def riseTrim (p q z i j d : Nat) :=
  Nat.gcd (riseCross p q i j) (residual (netJoint p q z i j) d)

def riseZ (p q z : Nat) := debtLCM p q (primeRows z)

def riseRemainder (p q z : Nat) :=
  ((primeRows z) ×ˢ (primeRows z)).lcm (fun v=>riseTrim p q z v.1 v.2 (riseZ p q z))

theorem rise_floor_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z) {l : Finset Nat}
    (hl : ∀ i∈l, CornerIndex z i) :
    riseFloor p q z l∣cornerNum p q z :=
  Finset.lcm_dvd fun i hi=>rise_cost_dvd hp hq hz (hl i hi)

theorem rise_trim_div (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hu : lossDiv p q i∣d) (hv : lossDiv p q j∣d) :
    cornerRaw p q z i j ∣ riseTrim p q z i j d*d := by
  have hr := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  have hg := corner_net hp hq hi hj
  have hh : 0<netJoint p q z i j := by
    apply Nat.gcd_pos_of_pos_left
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hp hi.1)))
  apply (residual_spec hr).mp
  exact Nat.dvd_gcd ((residual_spec hr).mpr
    (rise_cross_div hp hq hi.1 hj.1 hi.2.2 hj.2.2 hj.2.1 hi.2.1 hu hv))
    (corner_restrict hr hh hg (Nat.dvd_refl _))

theorem rise_trim_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z∣riseRemainder p q z*riseZ p q z := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  rw [corner_exact hp hq hz' ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hij
  obtain ⟨u,v,hu,hv,hd⟩ := prime_cut_raw hp' hq' hi hj
  have hui := (prime_rows_iff hz').mpr hu
  have hvi := (prime_rows_iff hz').mpr hv
  have hu' : lossDiv p q u ∣ riseZ p q z := Finset.dvd_lcm hui
  have hv' : lossDiv p q v ∣ riseZ p q z := Finset.dvd_lcm hvi
  have hh := rise_trim_div hp' hq' hz' hu.1 hv.1 hu' hv'
  have he : (u,v)∈((primeRows z) ×ˢ (primeRows z)) := Finset.mem_product.mpr ⟨hui,hvi⟩
  have hx : riseTrim p q z u v (riseZ p q z)∣riseRemainder p q z :=
    Finset.dvd_lcm (f:=fun e : Nat × Nat =>riseTrim p q z e.1 e.2 (riseZ p q z)) he
  exact Nat.dvd_trans hd (Nat.dvd_trans hh (Nat.mul_dvd_mul_right hx _))

end A211384Rounding
#print axioms A211384Rounding.rise_floor_dvd
#print axioms A211384Rounding.rise_trim_div
#print axioms A211384Rounding.rise_trim_cover
