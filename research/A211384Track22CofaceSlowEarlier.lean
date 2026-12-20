import A211384Track22CofaceSlowWeakCap

/-!
# Controlling larger quotients with early doubling at intermediate scales
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_earlier (hd : 1<d)
    (hp : 0<p) (hl : p≤2^i) (hk : k≤b)
    (hh : ∀ u, d≤u → u<p*d → Q 2 u*k<b) :
    Q p d*k^i≤b^i := by
  induction i generalizing p with
  | zero =>
    rw [Nat.pow_zero] at hl
    rw [show p=1 by omega, Nat.pow_zero,Nat.pow_zero]
    have ht := quot 1 d
    rw [Nat.one_mul] at ht
    rw [Nat.mul_one]
    exact Nat.le_of_mul_le_mul_right (by rw [ht,Nat.one_mul];exact Nat.le_refl _) (positive (by omega : 0<d))
  | succ i ih =>
    by_cases he : p≤2^i
    · rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
      exact Nat.mul_le_mul (ih hp he hh) hk
    let v := (p+1)/2
    have hv : 0<v := by unfold v;omega
    have hm := Nat.pow_pos (n:=i) (by decide : 0<2)
    have hd' := Nat.le_mul_of_pos_left d hv
    have hg := Nat.mul_lt_mul_of_pos_right (by unfold v;omega : v<p) (by omega : 0<d)
    have ht := hh (v*d) hd' hg
    have hb := ih hv (by rw [Nat.pow_succ] at hl;unfold v;omega)
      (fun u hu' hu''=>hh u hu' (by omega))
    have hw : Q p d≤Q 2 (v*d)*Q v d := by
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
      rw [quot,Nat.mul_assoc,quot,quot,←Nat.mul_assoc]
      exact term_mono (Nat.mul_le_mul_right _ (by unfold v;omega))
    rw [Nat.pow_succ',Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_right _ hw) (by
      rw [Nat.mul_mul_mul_comm];exact Nat.mul_le_mul (Nat.le_of_lt ht) hb)

end A211384Rounding
#print axioms A211384Rounding.slow_earlier
