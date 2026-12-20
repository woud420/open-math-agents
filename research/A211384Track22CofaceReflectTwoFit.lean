import A211384Track22CofaceReflectPowers

/-!
# Rounding above the base with an odd multiplier just below twice the side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_two_fit (hp : 1<p) (hr : 1<r) (hx : 4≤x)
    (hq : 2*r<q) :
    ∃ v t, 0<v ∧ ¬2∣v ∧ 1<t ∧ t<r*x ∧ r*x≤2*t ∧ p*(r*x)≤v*t ∧
      2*(v*t)≤p*(q*x) := by
  let v := 2*p-1
  let t := (p*(r*x)-1)/v+1
  have hv : 0<v := by unfold v;omega
  have hv' : v+1=2*p := by unfold v;omega
  have hz := Nat.mul_le_mul hx hr
  rw [Nat.mul_comm x r] at hz
  have hs : 8≤r*x := hz
  have hw := Nat.le_mul_of_pos_left (r*x) (by omega : 0<p)
  have ha : p*(r*x)≤v*t ∧ v*t<p*(r*x)+v := by
    have hm := Nat.div_add_mod (p*(r*x)-1) v
    have hl := Nat.mod_lt (p*(r*x)-1) hv
    unfold t
    rw [Nat.mul_succ]
    omega
  have ht : r*x≤2*t := by
    have hi := Nat.mul_le_mul_right t (show v≤2*p by omega)
    rw [Nat.mul_comm 2 p,Nat.mul_assoc] at hi
    exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0<p)
  have hu : t<r*x := by
    have he := Nat.mul_le_mul_left (v-p) hs
    have hj := Nat.mul_le_mul_right (r*x) (show p≤v by omega)
    rw [Nat.mul_comm (v-p) 8,Nat.sub_mul] at he
    have hk : v≤v*(r*x)-p*(r*x) := by omega
    exact Nat.lt_of_mul_lt_mul_left (by omega : v*t<v*(r*x))
  refine ⟨v,t,hv,by unfold v;omega,by omega,hu,ht,ha.1,?_⟩
  have hh := Nat.mul_le_mul_left p (Nat.mul_le_mul_right x hq)
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm p 2] at hh
  have := Nat.mul_le_mul_left p hx
  rw [Nat.mul_comm p 4] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.reflect_two_fit
