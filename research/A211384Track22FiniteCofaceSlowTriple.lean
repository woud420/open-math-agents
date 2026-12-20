import A211384Track22FiniteCofaceSlowModulus

/-!
# Bounding the accumulated greedy growth by a logarithmic power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_total (hw : 3≤w) (hx : w≤x) (hu : x≤3*w) :
    a x≤x*a w^(2*x.log2+2) := by
  have hy := positive (by omega : 0<w)
  have ha := face_window_fee (b:=a w^(2*x.log2+2)) (by omega) hx
    (fun d hd hd'=>le_trans (slow_modulus (by omega : 0<d) (by omega : 1<w) (by omega))
      (Nat.pow_le_pow_right hy (by have := five_log_mono (by omega : 0<d) hd';omega)))
  have hb := Nat.le_self_pow (by omega : 2*x.log2+2≠0) (a w)
  have hc := Nat.mul_le_mul_right (a w^(2*x.log2+2)) (show x-w+1≤x by omega)
  rw [Nat.succ_mul] at hc
  omega

theorem slow_triple (hw : 3≤w) (hx : w≤x) (hu : x≤3*w) :
    a x≤a w^(2*w.log2+8) := by
  have hv := above (by omega : 1<w)
  have hl : x≤a w^2 := by
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_right (a w) (show 3≤a w by omega)
    omega
  have he : x.log2≤w.log2+2 := by
    have ht := Nat.lt_log2_self (n:=w)
    have hh := (Nat.le_log2 (by omega : x≠0)).mp (Nat.le_refl _)
    have hf : 2^x.log2<2^(w.log2+3) := by rw [show w.log2+3=w.log2+1+2 by omega,Nat.pow_add];omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hf
    omega
  apply le_trans (slow_total hw hx hu)
  apply le_trans (Nat.mul_le_mul_right _ hl)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.slow_total
#print axioms A211384Rounding.slow_triple
