import A211384Track22FiniteJointLossOrbitRemain

/-!
# The five pairings give a seven-halves estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_five_aux {A R S T U V E F G H I Y B C D : Nat}
    (h₁ : R*V*D≤Y*E) (h₂ : S*V*D≤Y*F) (h₃ : R*T*B≤Y*G)
    (h₄ : S*U*C≤Y*H) (h₅ : T*U*C≤Y*I)
    (h₆ : E*F*I*A≤Y) (h₇ : G*H*A≤Y) :
    B*C^2*D^2*(R*S*T*U*V*A)^2≤Y^7 := by
  have h₈ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
    (Nat.mul_le_mul h₃ (Nat.mul_le_mul h₄ h₅))
  have h₉ := Nat.mul_le_mul_right (A^2) h₈
  rw [show Y^7=Y^5*(Y*Y) by ring]
  exact le_trans (le_of_eq (by ring)) (le_trans h₉
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₆ h₇))))

theorem Prior.joint_orbit_five (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hu : IsPrime u) (hv : IsPrime v) (hl : 5≤p)
    (hi : p<r) (hj : r<s) (hk : s<t) (hu' : t<u) (hv' : u<v)
    (hx : 0<x) (hd : d=p*(r*(s*(t*(u*(v*x)))))) (hn : d≤n) :
    a (2*(r*(s*(u*(v*x)))))*a (2*(r*(s*(t*(v*x)))))^2*a (2*(r*(s*(t*(u*x)))))^2*(Q p (2*(s*(t*(u*(v*x)))))*Q p (2*(r*(t*(u*(v*x)))))*Q p (2*(r*(s*(u*(v*x)))))*Q p (2*(r*(s*(t*(v*x)))))*Q p (2*(r*(s*(t*(u*x)))))*a (2*(r*(s*(t*(u*(v*x)))))))^2≤a (d-1)^7 := by
  have h₀ := joint_orbit_last hp hr hs ht hu hv hl hi hj hk hu' hv'
  have he := odd_prime_not_even hp (by omega)
  have ho := odd_prime_not_even hr (by omega)
  have hq := odd_prime_not_even hs (by omega)
  have ht₀ := odd_prime_not_even ht (by omega)
  have hu₀ := odd_prime_not_even hu (by omega)
  have hv₀ := odd_prime_not_even hv (by omega)
  have hs₁ := lane_small_prime hs (by omega)
  have ht₁ := lane_small_prime ht (by omega)
  have hr₁ := lane_small_prime hr (by omega)
  have h₁ := h.joint_orbit_end hp hr hv hl hi (by omega) (by omega) h₀
    (by repeat' first | apply Nat.mul_pos | omega : 0<s*(t*(u*x))) (by rw [hd];ac_rfl) hn
  have h₂ := h.joint_orbit_end hp hs hv hl (by omega) (by omega) (by omega) h₀
    (by repeat' first | apply Nat.mul_pos | omega : 0<r*(t*(u*x))) (by rw [hd];ac_rfl) hn
  have h₃ := h.joint_orbit_mid hp hr ht hl hi (by omega) (by omega) (by omega) (by omega)
    (by repeat' first | apply Nat.mul_pos | omega : 0<s*(u*(v*x))) (by rw [hd];ac_rfl) hn
  have h₄ := h.joint_orbit_mid hp hs hu hl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by repeat' first | apply Nat.mul_pos | omega : 0<r*(t*(v*x))) (by rw [hd];ac_rfl) hn
  have h₅ := h.joint_orbit_mid hp ht hu hl (by omega) hu' (by omega) (by omega) (by omega)
    (by repeat' first | apply Nat.mul_pos | omega : 0<r*(s*(v*x))) (by rw [hd];ac_rfl) hn
  have h₆ := h.joint_orbit_remain ho ht₀ hl hi hj hk
    (by repeat' first | apply Nat.mul_pos | omega : 0<u*(v*x)) hd hn
  have h₇ := h.span_double_remains (by omega : 3≤p) ho hi hj
    (by repeat' first | apply Nat.mul_pos | omega : 0<t*(u*(v*x))) hd hn
  apply joint_orbit_five_aux (E:=Q (jointOrbitRoom p) (2*(s*(t*(u*(v*x)))))) (F:=Q (jointOrbitRoom p) (2*(r*(t*(u*(v*x))))))
    (G:=Q (spanRoom p) (2*(s*(t*(u*(v*x)))))) (H:=Q (spanRoom p) (2*(r*(t*(u*(v*x)))))) (I:=Q (spanRoom p) (2*(r*(s*(u*(v*x))))))
  · convert h₁ using 1 <;> ac_rfl
  · convert h₂ using 1 <;> ac_rfl
  · convert h₃ using 1 <;> ac_rfl
  · convert h₄ using 1 <;> ac_rfl
  · convert h₅ using 1 <;> ac_rfl
  · exact h₆
  exact h₇

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_five_aux
#print axioms A211384Rounding.Prior.joint_orbit_five
