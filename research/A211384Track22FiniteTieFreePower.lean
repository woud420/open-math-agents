import A211384Track22FiniteTieFreeCollect
import A211384Track22Smooth

/-!
# The full loss of any small prime witness exceeds a prescribed power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_extra_power (ht : IsPrime t) (hu : 0<u) (hh : t∣residual u v)
    (hv : t^k∣v) : t^(k+1)∣u := by
  obtain ⟨m,y,he,hn⟩ := strip_power hu ht
  by_cases hm : k<m
  · rw [he]
    exact Nat.dvd_trans (Nat.pow_dvd_pow t hm) (Nat.dvd_mul_right ..)
  apply False.elim
  apply hn
  apply Nat.dvd_trans hh
  apply (residual_spec hu).mpr
  rw [he,Nat.mul_comm y]
  exact Nat.mul_dvd_mul_right (Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) hv) _

def tieCapital (b k x : Nat) :=
  ((Nat.factorial b)^(k+1))^(x.log2+1)

theorem tie_capital_pos (b k x : Nat) : 0<tieCapital b k x :=
  Nat.pow_pos (Nat.pow_pos (Nat.factorial_pos _))

theorem tie_extra_high (ht : IsPrime t) (hu : 0<u) (hh : t∣residual u (tieCapital b k x))
    (hb : t≤b) : ∃ j, x^(k+1)<t^j ∧ t^j∣u := by
  let m := (k+1)*(x.log2+1)
  have h₁ := ht.large
  have h₂ : t^m∣tieCapital b k x := by
    rw [tieCapital,←Nat.pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) hb) _
  refine ⟨m+1,?_,tie_extra_power ht hu hh h₂⟩
  have h₃ := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=x)) (by omega : k+1≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (x.log2+1)] at h₃
  exact Nat.lt_of_lt_of_le h₃ (Nat.le_trans (Nat.pow_le_pow_left h₁ m)
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

theorem tie_at_K (hp : 1<p) (hx : 0<x) (hi : 0< i) (hl : i<x) (hv : i∣x) :
    tieAt p x i∣K p x := by
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
  rw [pitch hp hx]
  exact ((part_spec ..).mp (Nat.dvd_refl _)) _ (Nat.mul_pos (by omega) hi)
    (Nat.mul_lt_mul_of_pos_left hl (by omega)) (Nat.mul_dvd_mul_left _ hv)

end A211384Rounding
#print axioms A211384Rounding.tie_extra_power
#print axioms A211384Rounding.tie_capital_pos
#print axioms A211384Rounding.tie_extra_high
#print axioms A211384Rounding.tie_at_K
