import A211384Track22FiniteFourthEarly

/-!
# An induction on the powers covered by small prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem RungEarly.lower (h : RungEarly p z k b) (hp : 0<p) (hj : j≤k) :
    RungEarly p z j b :=
  fun r hr hu hn=>h r hr (le_trans hu (Nat.pow_le_pow_right hp hj)) hn

theorem root_increment {Y R D X T B : Nat} (hy : 1<Y) (hr : 0<R) (hb : 0<B)
    (hc : D^k*X*R^(d-2)≤B^k*Y^d)
    (hd : Y^u≤T^b*D) (hx : Y^v<T*X)
    (hs : T*B≤R) (he : b*k+1≤d-2) (hv : 0<b) : u*k+v<d := by
  have ht : Y^(u*k+v)<T^(b*k+1)*(D^k*X) := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.pow_succ,Nat.pow_mul,Nat.mul_mul_mul_comm,←Nat.mul_pow]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (Nat.pow_pos (by omega))))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _))
  have hs' : T^(b*k+1)*B^k≤R^(d-2) := by
    have hu := Nat.le_mul_of_pos_left k hv
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega : k≤b*k+1)))
    rw [←Nat.mul_pow]
    exact le_trans (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_right hr he)
  apply (Nat.pow_lt_pow_iff_right hy).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=B^k)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos hb))
  rw [show B^k*(T^(b*k+1)*(D^k*X))=D^k*X*(T^(b*k+1)*B^k) by ac_rfl]
  exact le_trans (Nat.mul_le_mul_left _ hs') hc

theorem Peak.root_linear (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (he : RungEarly p z k b) (hb : 0<b)
    (hv : 2≤u) (hd : a (z-1)^u≤c*Q p z) (hx : a (z-1)^(u+1)<c*a z)
    (hm : c*b≤a (Nat.sqrt z)) :
    u*k+(u+1)<z.primeFactors.card := by
  have hy := step_base_size (by omega : 26≤z)
  have hh' : 2<z.primeFactors.card := by
    have h₀ := h.rung_scale_many hz hs hf hh hp (k:=0)
      (fun r hr=>by rw [Nat.pow_zero];exact (Nat.mem_primeFactors.mp hr).1.one_lt)
    omega
  induction k with
  | zero =>
    have hw := h.root_paid hz hs hf hh hp he hb
    exact root_increment (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega))) hb hw
      (b:=1) (u:=u) (by rw [Nat.pow_one];exact hd) hx hm (by omega) (by decide)
  | succ k ih =>
    have hu := ih (he.lower (by omega) (by omega))
    have := Nat.le_mul_of_pos_left k (show 0<u by omega)
    exact root_increment (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega))) hb
      (h.root_paid hz hs hf hh hp he hb) (b:=1) (u:=u) (by rw [Nat.pow_one];exact hd) hx hm
      (by omega) (by decide)

end A211384Rounding
#print axioms A211384Rounding.RungEarly.lower
#print axioms A211384Rounding.root_increment
#print axioms A211384Rounding.Peak.root_linear
