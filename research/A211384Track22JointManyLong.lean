import A211384Track22JointManyShort

/-!
# Compression of complete quotients using the long array
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H D : Nat} {l : List Nat}

def manyLarge (b H m : Nat) := b^(12*2^(m+30))*H

theorem many_q_mono (hx : 0<x) (hp : p≤q) : Q p x≤Q q x := by
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot,quot]
  exact term_mono (Nat.mul_le_mul_right _ hp)

theorem many_power_le (hf : ∀ d, 1<d → d≤p*x → Q 2 d^D≤H)
    (hx : 1<x) (hp' : 0<p) (ht : p≤2^k) (hh : 0<H) : Q p x^D≤H^k := by
  induction k with
  | zero =>
    apply Nat.le_trans (Nat.pow_le_pow_left (many_q_mono (by omega : 0<x) ht) _)
    exact many_power (by decide) hf hx (by rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_mul_of_pos_left x hp')
  | succ k ih =>
    by_cases he : p≤2^k
    · exact Nat.le_trans (ih he) (Nat.pow_le_pow_right hh (by omega))
    apply Nat.le_trans (Nat.pow_le_pow_left (many_q_mono (by omega : 0<x) ht) _)
    have hp := Nat.pow_pos (by decide : 0<2) (n:=k)
    have hi := Nat.le_mul_of_pos_left x hp
    have hj := Nat.mul_le_mul_right x (Nat.le_of_lt (Nat.lt_of_not_ge he))
    rw [Nat.pow_succ',q_mul hp (by omega),Nat.mul_pow,Nat.pow_succ']
    exact Nat.mul_le_mul (hf _ (by omega) hj) (many_power (by decide) hf hx hj)

theorem ManyCenters.above (h : ManyCenters b A (x/10) l) (hx : 100≤x) :
    ManyCenters b A x (l.drop 2) := by
  cases l with
  | nil => exact ⟨by simp,by simp⟩
  | cons i l =>
    have hi := h.first.1
    have hh := h.tail (by omega : 10*(4*(x/10))≤9*i)
    cases l with
    | nil => exact ⟨by simp,by simp⟩
    | cons j l =>
      have hj := hh.first.1
      exact hh.tail (by omega : 10*x≤9*j)

theorem ManyCenters.long (h : ManyCenters b A (p*x/10) l)
    (hn : Prior n) (hh : 2*A<n) (hd : HighAt A d) (hb : 0<b)
    (hx : 1<x) (hp' : 0<p) (hy : 100≤p*x) (ha : p*x≤A)
    (hi : 2*i+2≤l.length) (hu : i≤m) (hk : p≤2^k) :
    Q p x^(2^i)≤(manyLarge b (Q 2 d) m)^k := by
  apply many_power_le _ hx hp' hk
  · exact Nat.mul_pos (Nat.pow_pos hb) (q_pos (by decide) (by have := hd.large;omega))
  intro z hz hw
  have hc := ((h.above hy).less hw).square hn hh hd.best hb (by omega) hz
    (by rw [List.length_drop];omega : 2*i≤_)
  have ht := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : i≤m+30)
  exact Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))

end A211384Rounding
#print axioms A211384Rounding.many_q_mono
#print axioms A211384Rounding.many_power_le
#print axioms A211384Rounding.ManyCenters.above
#print axioms A211384Rounding.ManyCenters.long
