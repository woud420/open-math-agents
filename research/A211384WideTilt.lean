import A211384WideArcCurve

/-!
# Descent at a scaled endpoint

Suppose x is divisible by X, the target A by X², and the initial
deficit is cX. An exact tangent at x and x+d forces X∣cQ for
the second deficit Q, even without a coprimality condition on c.
-/

namespace A211384Wide
set_option maxHeartbeats 2000000

theorem square_identity {A P Q x y u v : ℕ} (hxy : x<y) (huv : v<u)
    (h₀ : x*u+P=A) (h₁ : y*v+Q=A) (hq : Q<P) :
    let d := y-x
    let D := u-v
    let k := d*D
    (d*u+D*x)^2+4*k*P=4*k*A+(k+(P-Q))^2 := by
  intro d D k
  have h₂ : d*v+Q=D*x+P := by
    have h₂' : x*u=x*v+D*x := by rw [show u=v+D by unfold D;omega];ring
    have h₁' : y*v=x*v+d*v := by rw [show y=x+d by unfold d;omega];ring
    omega
  have h₃ : d*u=d*v+k := by rw [show u=v+D by unfold D;omega,mul_add]
  have h₄ : d*u=D*x+(k+(P-Q)) := by omega
  have h₅ : 4*k*(x*u)=4*(d*u)*(D*x) := by unfold k;ring
  rw [←h₀,mul_add,h₅,h₄]
  ring

theorem scaled_divisor {X A P Q c x y u v : ℕ}
    (hx : 0<X) (ha : X^2∣A) (hp : P=c*X)
    (hd : X∣x) (hxy : x<y)
    (h₀ : x*u+P=A) (h₁ : y*v+Q=A)
    (he : ((y-x)*u+(u-v)*x)^2=4*((y-x)*(u-v))*A) :
    X∣c*Q := by
  have h₂ : X∣(y-x)*u+(u-v)*x := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (by rw [he];exact dvd_mul_of_dvd_right ha _)
  have h₃ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hd (u-v))).mp h₂
  have h₄ : X∣c*(y-x) := by
    obtain ⟨a,ha'⟩ := ha
    obtain ⟨b,hb⟩ := hd
    rw [ha',hp,hb,mul_comm c, mul_assoc,←mul_add,sq,mul_assoc] at h₀
    have h₅ := Nat.eq_of_mul_eq_mul_left hx h₀
    have h₆ : X∣(y-x)*(b*u+c) := by rw [h₅];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    rw [mul_add,mul_left_comm] at h₆
    rw [mul_comm]
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h₃ b)).mp h₆
  have h₅ : X∣c*y := by
    rw [show y=x+(y-x) by omega,mul_add]
    exact dvd_add (dvd_mul_of_dvd_right hd _) h₄
  have h₆ : X∣c*A := dvd_mul_of_dvd_right ((dvd_pow_self X (by decide : 2≠0)).trans ha) c
  rw [←h₁,mul_add,←mul_assoc] at h₆
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₅ _)).mp h₆


theorem scaled_twist {X A P Q c x y u v : ℕ}
    (hx : 0<X) (ha : X^2∣A) (hp : P=c*X)
    (hd : X∣x) (hxy : x<y) (huv : v<u)
    (h₀ : x*u+P=A) (h₁ : y*v+Q=A) (hq : Q<P) (hne : ¬X∣c*Q) :
    NearSquare A (max P ((y-x)*(u-v))) := by
  let k := (y-x)*(u-v)
  let T := (y-x)*u+(u-v)*x
  let R := k+(P-Q)
  let W := max P k
  have hk : 0<k := Nat.mul_pos (by omega) (by omega)
  have hu : 0<u := by omega
  have ht : 0<T := by unfold T;exact lt_of_lt_of_le (Nat.mul_pos (by omega) hu) (Nat.le_add_right ..)
  have he : T^2+4*k*P=4*k*A+R^2 := square_identity hxy huv h₀ h₁ hq
  have h₂ : 4*k*P ≤ 4*W^2 := by
    rw [sq,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_max_right ..) (le_max_left ..))
  have h₃ : R^2 ≤ 4*W^2 := by
    have hr : R≤2*W := by unfold R W;omega
    exact (Nat.pow_le_pow_left hr 2).trans_eq (by ring)
  change NearSquare A W
  rcases lt_trichotomy (4*k*P) (R^2) with h|h|h
  · exact ⟨4*k,T,R^2-4*k*P,by positivity,by unfold W;omega,ht,by omega,by omega,
      Or.inl (by omega)⟩
  · have e : T^2=4*k*A := by omega
    exact (hne (scaled_divisor hx ha hp hd hxy h₀ h₁ e)).elim
  exact ⟨4*k,T,4*k*P-R^2,by positivity,by unfold W;omega,ht,by omega,by omega,
      Or.inr (by omega)⟩

#print axioms scaled_twist
end A211384Wide
