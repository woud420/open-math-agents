import A211384Track22FiniteCornerRisePrivate

/-!
# The unexplained factor of the denominator controls the available scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def riseShared (p q z : Nat) := Nat.gcd (requirement p q z) (riseZ p q z)
def riseExtra (p q z : Nat) := residual (requirement p q z) (riseZ p q z)

theorem rise_product (p q z : Nat) :
    riseExtra p q z*riseShared p q z=requirement p q z := residual_mul ..

theorem rise_extra_bound (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    riseExtra p q z∣riseRemainder p q z :=
  (residual_spec (requirement_pos (Nat.zero_lt_of_lt hp.large)
    (Nat.zero_lt_of_lt hq.large) (Nat.zero_lt_of_lt hz))).mpr
      (rise_trim_cover hp hq hz ha hb)

theorem rise_shared_large (hp : 1<p) (hq : 1<q) (hz : 0<z)
    (hh : riseExtra p q z*m≤slots p q z) :
    m*cornerNum p q z<riseShared p q z := by
  apply Nat.lt_of_mul_lt_mul_left (a:=riseExtra p q z)
  rw [rise_product,←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (corner_num_slots hp hq hz).1

theorem Peak.rise_local (h : Peak p q z) (hc : ¬IsPrime z)
    (hm : 0<m) (hh : riseExtra p q z*m≤slots p q z) :
    ∃ l⊆primeRows z, RiseCore p q z m (riseShared p q z) l := by
  have hz := Nat.zero_lt_of_lt h.base
  apply rise_core _ (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)
    hz hm (rise_shared_large h.pair.left.large h.pair.right.large hz hh) (Nat.gcd_dvd_right ..)
  intro i hi
  have hu := (prime_rows_iff hz).mp hi
  exact ⟨hu.1,rise_cut_large h.base hc hu⟩

theorem Peak.rise_final (h : Peak p q z) (hc : ¬IsPrime z)
    (hd : lossDiv p q z∣riseZ p q z) :
    ∃ l⊆primeRows z, RiseCore p q z 1 (lossDiv p q z) l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hn := Nat.mul_pos (Nat.mul_pos hp hq) hz
  have hm := Nat.pos_of_mul_pos_right (show 0<multiplier (p*q*z)*modulus (p*q*z) by
    rw [multiplier_eq hn]; exact positive hn)
  apply rise_core _ hp hq hz (by decide) _ hd
  · intro i hi
    have hu := (prime_rows_iff hz).mp hi
    exact ⟨hu.1,rise_cut_large h.base hc hu⟩
  rw [Nat.one_mul,need_greedy hp hq hz]
  apply Nat.lt_of_mul_lt_mul_left (a:=multiplier (p*q*z))
  refine Nat.lt_of_lt_of_le h.corner_num_lower ?_
  rw [Nat.mul_comm]
  have hv := requirement_pos hp hq hz
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hv) hm)
    ((residual_spec hv).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.rise_product
#print axioms A211384Rounding.rise_extra_bound
#print axioms A211384Rounding.rise_shared_large
#print axioms A211384Rounding.Peak.rise_local
#print axioms A211384Rounding.Peak.rise_final
