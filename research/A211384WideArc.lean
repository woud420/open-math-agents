import A211384WideLinearPower

/-!
# The exact tangent at width X²

Suppose A=T², xu=T²−X² and yv=T²−1. Put Y=X−1 and
k=(y−x)(u−v). The vanishing discriminant splits as the product
of k−Y² and k−(X+1)². A divisor of Y and y−x larger than four
eliminates the second root. When Y divides T−1 the remaining
root gives an integral Q with Qx=2(T−X) and Qy=2(T−1).
-/

namespace A211384Wide
set_option maxHeartbeats 1800000

private theorem root {k X Y : ℕ} (hx : X=Y+1)
    (he : 4*k*X^2=(k+(X^2-1))^2) :
    k=Y^2 ∨ k=(X+1)^2 := by
  have hx₀ : 0<X := by omega
  have h₀ : 1≤X^2 := Nat.one_le_pow _ _ hx₀
  zify [h₀] at he hx
  have h₁ : ((k:ℤ)-Y^2)*(k-(X+1)^2)=0 := by
    rw [hx] at he ⊢
    linear_combination -he
  rcases mul_eq_zero.mp h₁ with h|h
  · exact .inl (by exact_mod_cast sub_eq_zero.mp h)
  exact .inr (by exact_mod_cast sub_eq_zero.mp h)

private theorem negative_root {k X Y F : ℕ} (hx : X=Y+1)
    (he : 4*k*X^2=(k+(X^2-1))^2)
    (hf : 4<F) (hf' : F∣Y) (hk : F∣k) : k=Y^2 := by
  rcases root hx he with h|h
  · exact h
  have h₀ : k=Y*(Y+4)+4 := by rw [h,hx];ring
  rw [h₀] at hk
  exact (hf.not_ge (Nat.le_of_dvd (by decide)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left hf' _)).mp hk))).elim

theorem perfect_twist {X Y F x y u v T : ℕ} (hx : X=Y+1)
    (hxy : x<y) (huv : v<u) (h₀ : x*u+X^2=T^2) (h₁ : y*v+1=T^2)
    (hf : 4<F) (hf' : F∣Y) (hd : F∣y-x) :
    NearSquare (T^2) (max (X^2) ((y-x)*(u-v))) ∨
      (y-x)*(u-v)=Y^2 ∧ (y-x)*v=Y*(T+1) := by
  let d := y-x
  let D := u-v
  let k := d*D
  let R := k+(X^2-1)
  let W := max (X^2) k
  let S := d*u+D*x
  have hD : 0<D := by unfold D;omega
  have hd₀ : 0<d := by unfold d;omega
  have hk : 0<k := Nat.mul_pos hd₀ hD
  have hu : 0<u := by omega
  have hs : 0<S := by unfold S;positivity
  have hx₀ : 0<X := by omega
  have hx₁ : 1≤X^2 := Nat.one_le_pow _ _ hx₀
  have h₂ : d*v+1=D*x+X^2 := by
    have h₂' : x*u=x*v+D*x := by rw [show u=v+D by unfold D;omega] ;ring
    have h₁' : y*v=x*v+d*v := by rw [show y=x+d by unfold d;omega] ;ring
    omega
  have h₃ : d*u=d*v+k := by rw [show u=v+D by unfold D;omega,mul_add]

  have he : S^2+4*k*X^2=4*k*T^2+R^2 := by
    have h₄ : d*u=D*x+R := by unfold R;omega
    have h₅ : S^2=4*k*(x*u)+R^2 := by
      unfold S
      have h₆ : 4*k*(x*u)=4*(d*u)*(D*x) := by unfold k;ring
      rw [h₆,h₄]
      ring
    rw [h₅,←h₀];ring
  have h₄ : 4*k*X^2≤4*W^2 := by
    rw [sq W,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_max_right ..) (le_max_left ..))
  have h₅ : R^2≤4*W^2 := by
    have hr : R≤2*W := by unfold R W;omega
    exact (Nat.pow_le_pow_left hr 2).trans_eq (by ring)
  change NearSquare (T^2) W ∨ _
  rcases lt_trichotomy (4*k*X^2) (R^2) with h|h|h
  · exact .inl ⟨4*k,S,R^2-4*k*X^2,by positivity,by unfold W;omega,hs,by omega,by omega,
      Or.inl (by omega)⟩
  · have h₆ : k=Y^2 := negative_root hx h hf hf' (dvd_mul_of_dvd_left hd D)
    have h₇ : S=2*Y*T := by
      apply (Nat.pow_left_injective (by decide : 2≠0))
      change S^2=(2*Y*T)^2
      rw [show S^2=4*k*T^2 by omega,h₆];ring
    refine .inr ⟨h₆,?_⟩
    change d*v=Y*(T+1)
    unfold S at h₇
    rw [hx] at h₂
    nlinarith only [h₂,h₃,h₆,h₇]
  exact .inl ⟨4*k,S,4*k*X^2-R^2,by positivity,by unfold W;omega,hs,by omega,by omega,
    Or.inr (by omega)⟩

#print axioms perfect_twist
end A211384Wide
