import A211384Track22OrbitStridePower

/-!
# A tripling bound for odd sides as small as five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_three (h : Peak p q (w+1)) (hw : 5≤w)
    (hp : 5≤p) (hd : 1<d) (he : 6*(p-1)*w+4*d≤q*(w+1)) :
    Q 2 d*a (w+1)<a (3*w) := by
  have ho := odd_prime_not_even h.pair.left (by omega)
  let u := (p-1)/2
  have hu : 2*u+1=p := by unfold u;omega
  have hj := Nat.mul_le_mul_left (p-3) hw
  have hi := congrArg (fun s=>s*w) hu
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hi
  have hl : p*(w+1)≤u*(3*w) := by
    rw [Nat.mul_succ,Nat.mul_left_comm u]
    rw [Nat.sub_mul,Nat.sub_mul] at hj
    omega
  apply h.orbit_one (by omega : 1<3*w) (by omega : 0<u) hl (by decide : 0<2) hd
    (by omega)
  rw [show p-2*u=1 by omega,Nat.one_mul,Nat.mul_left_comm u]
  rw [show 6*(p-1)=6*(2*u) by rw [show p-1=2*u by omega],Nat.mul_assoc 6, Nat.mul_assoc 2] at he
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_three
