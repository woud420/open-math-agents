import A211384Track22CofaceSlowBlock

/-!
# Half the side prime rounded down per doubling of the interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slow_stack (h : Prior n) (hw : 1<w) (hp : IsPrime p)
    (hi : 0<i) (he : p=2*i+1)
    (hy : 2*(p-1)*((i+1)*2^s*w)<y) (hn : p*y≤n)
    (ha : Q p y*k<b*Q p w) :
    k^(i*s)*a ((i+1)*w)≤b^(i*s)*a ((i+1)*2^s*w) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hb : (i+1)*2^s.succ=(i+1+i+1)*2^s := by
      rw [Nat.pow_succ',←Nat.mul_assoc,show (i+1)*2=i+1+i+1 by omega]
    have hd : (i+1+i)*2^s*w≤(i+1)*2^s.succ*w := by
      rw [hb];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hf : (i+1)*2^s*w≤(i+1+i)*2^s*w :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hu := ih (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans hf hd)) hy)
    have hv := h.slow_block hw hp (by omega) (Nat.pow_pos (by decide : 0<2) (n:=s))
      (by omega : 0<i+1) (by omega : i+1+i≤p) (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left _ hd) hy) hn ha
    rw [Nat.mul_succ,Nat.pow_add,Nat.pow_add,Nat.mul_right_comm _ (k^i),
      Nat.mul_right_comm _ (b^i)]
    exact Nat.le_trans (Nat.mul_le_mul_right (k^i) hu) (by
      rw [Nat.mul_assoc (b^(i*s)) _ (k^i),Nat.mul_assoc (b^(i*s)) _ (b^i),
        Nat.mul_comm _ (k^i),Nat.mul_comm _ (b^i)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans hv (Nat.mul_le_mul_left _ (term_mono hd))))

end A211384Rounding
#print axioms A211384Rounding.Prior.slow_stack
