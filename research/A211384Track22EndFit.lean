import A211384Track22SpanSuccessor

/-!
# Choosing an odd multiplier for two unbounded primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem end_room_wide (hp : 3≤p) (hs : p<s) (hx : p≤x) (hu : 120≤s) :
    ∃ m i, ¬2∣m ∧ p≤m ∧ m<2*p ∧ 2≤i ∧ p*i<2*s ∧
      2*s+4≤m*i ∧ m*m≤(2*p-m)*(s*x) := by
  let i := (2*s-1)/p
  have hi : p*i<2*s := by have := Nat.mul_div_le (2*s-1) p;unfold i;omega
  have hi' : 2*s≤p*i+p := by
    have := Nat.div_add_mod (2*s-1) p
    have := Nat.mod_lt (2*s-1) (by omega : 0<p)
    unfold i
    omega
  have hv : 2≤i := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by omega)
  by_cases h : 14≤p
  · refine ⟨2*p-5,i,by omega,by omega,by omega,hv,hi,?_,?_⟩
    · have ha := Nat.mul_le_mul_left (p-5) hv
      rw [Nat.mul_comm _ 2] at ha
      rw [show 2*p-5=p+(p-5) by omega,Nat.add_mul]
      omega
    have ha := Nat.mul_le_mul (by omega : 2*p-5≤2*s) (by omega : 2*p-5≤2*x)
    rw [Nat.mul_mul_mul_comm] at ha
    rw [show 2*p-(2*p-5)=5 by omega]
    omega
  refine ⟨2*p-1,i,by omega,by omega,by omega,hv,hi,?_,?_⟩
  · have ha := Nat.mul_le_mul_right i (by omega : p≤13)
    have hb := Nat.mul_le_mul_right i (by omega : 2≤p-1)
    rw [show 2*p-1=p+(p-1) by omega,Nat.add_mul]
    omega
  have hc := Nat.mul_le_mul (by omega : 2*p-1≤2*p) (by omega : 2*p-1≤2*p)
  rw [Nat.mul_mul_mul_comm] at hc
  have hd := Nat.mul_le_mul (by omega : 4*p≤s) hx
  rw [Nat.mul_assoc] at hd
  rw [show 2*p-(2*p-1)=1 by omega,Nat.one_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.end_room_wide
