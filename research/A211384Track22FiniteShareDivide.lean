import A211384Track22FiniteTieFreeQuotient

/-!
# Divisibility of the common quotient after removing a specified integer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieFree.mod_dvd (h : TieFree p x b c l) (hp : IsPrime p) (hx : 0<x) :
    modulus (p*x)∣c*b^(x.log2+1)*(fee p l*a x) := by
  have hp' := hp.large
  have hd : tieJoin (tieLayer p x b) l∣fee p l := by
    apply (tie_join_dvd _).mpr
    intro d hd
    have hv := h.deleted _ hd
    have hi := Nat.pos_of_dvd_of_pos hv.dvd hx
    apply Nat.dvd_trans (tie_layer_dvd (by omega) hi)
    apply Nat.dvd_trans _ (fee_dvd hd)
    apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
    rw [←quot]
    exact Nat.mul_dvd_mul_left _ (divides hv.dvd)
  rw [←Nat.mul_assoc]
  apply tie_fund_mod hp hx (Nat.dvd_mul_left ..)
  intro i hi he hv
  have ht := (residual_spec (tie_at_pos (by omega : 0<p) hi)).mp (h.exact _ hi he hv)
  rw [Nat.mul_comm] at ht
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mp
  rw [Nat.mul_comm c,Nat.mul_assoc]
  exact Nat.dvd_trans ht (Nat.mul_dvd_mul
    (Nat.pow_dvd_pow b (Nat.succ_le_succ (five_log_mono hi he.le))) (Nat.mul_dvd_mul_left _ hd))

theorem TieFree.share (h : TieFree p x b (K p (q*x)*j) l) (hp : IsPrime p)
    (hq : 1<q) (hx : 0<x) (hm : a (p*x)=modulus (p*x)) :
    tieShare p q x ∣ j*b^(x.log2+1)*fee p l := by
  have hv := h.mod_dvd hp hx
  rw [←hm,←quot,←Nat.mul_assoc] at hv
  rw [tie_share_pitch hp.large hq hx,residual_spec (q_pos (by have := hp.large;omega) hx)]
  have ht := Nat.dvd_of_mul_dvd_mul_right (positive hx) hv
  exact Nat.dvd_trans ht (dvd_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.TieFree.mod_dvd
#print axioms A211384Rounding.TieFree.share
