import A211384WideABC

/-!
# A tangent based at a short left endpoint cannot be exact

Suppose X² divides A and x is a multiple of X with xu=A−X.
Then u is coprime to X. For y=x+d with yv strictly between xu
and A, an exact tangent square would force X∣d and then X∣yv.
There is no multiple of X strictly between A−X and A.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2300000

theorem endpoint_coprime {A X x u : ℕ} (hx : 0<X) (ha : X^2∣A) (hd : X∣x)
    (he : x*u+X=A) : X.Coprime u := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hd
  rw [hn,mul_assoc,←Nat.mul_succ,hm,sq,mul_assoc] at he
  have h₀ := Nat.eq_of_mul_eq_mul_left hx he
  have h₁ : (n*u+1).Coprime u := by
    rw [mul_comm n,Nat.coprime_comm,Nat.coprime_mul_left_add_right]
    simp
  exact h₁.of_dvd_left ⟨m,h₀⟩

theorem endpoint_twist {A X x u d D Q : ℕ} (hx : 0<X) (ha : X^2∣A) (hd : X∣x)
    (he : x*u+X=A) (he' : (x+d)*(u-D)+Q=A) (hD : 0<D) (hD' : D<u)
    (h : 0<d) (hq : 0<Q) (hq' : Q<X) :
    NearSquare A (max X (d*D)) := by
  let k := d*D
  let T := d*u+D*x
  let R := k+(X-Q)
  let W := max X k
  have hk : 0<k := Nat.mul_pos h hD
  have hu : 0<u := by omega
  have ht : 0<T := by unfold T; positivity
  have hw : 0<W := by unfold W;omega
  have h₀ : d*u+Q=x*D+X+k := by
    rw [Nat.mul_sub,add_mul,add_mul] at he'
    have h₀ := Nat.mul_le_mul_left (x+d) hD'.le
    rw [add_mul,add_mul] at h₀
    unfold k
    omega
  have h₁ : T^2 + 4*k*X = 4*k*A + R^2 := by
    have hr : d*u = D*x+R := by unfold R;rw [mul_comm D];omega
    have h₂ : T^2 = 4*k*(x*u)+R^2 := by
      unfold T
      have h₃ : 4*k*(x*u) = 4*(d*u)*(D*x) := by unfold k;ring
      rw [h₃,hr]
      ring
    rw [h₂,←he]
    ring
  have h₂ : 4*k*X ≤ 4*W^2 := by
    rw [sq,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_max_right ..) (le_max_left ..))
  have h₃ : R^2 ≤ 4*W^2 := by
    have hr : R≤2*W := by unfold R W;omega
    exact (Nat.pow_le_pow_left hr 2).trans_eq (by ring)
  change NearSquare A W
  rcases lt_trichotomy (4*k*X) (R^2) with h'|h'|h'
  · exact ⟨4*k,T,R^2-4*k*X,by positivity,by unfold W;omega,ht,by omega,by omega,
      Or.inl (by omega)⟩
  · have e : T^2 = 4*k*A := by omega
    have hd₁ : X∣T := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (by rw [e];exact dvd_mul_of_dvd_right ha _)
    have hd₂ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hd D)).mp hd₁
    have hd₃ := (endpoint_coprime hx ha hd he).dvd_of_dvd_mul_right hd₂
    have hd₄ := dvd_mul_of_dvd_left (dvd_add hd hd₃) (u-D)
    have hd₅ : X∣A := (dvd_pow_self X (by decide : 2≠0)).trans ha
    rw [←he'] at hd₅
    exact False.elim (hq'.not_ge (Nat.le_of_dvd hq ((Nat.dvd_add_right hd₄).mp hd₅)))
  exact ⟨4*k,T,4*k*X-R^2,by positivity,by unfold W;omega,ht,by omega,by omega,
      Or.inr (by omega)⟩

theorem endpoint {A X x u y v : ℕ} (hx : 4≤X) (hx' : X≤x) (ha : X^2∣A)
    (hd : X∣x) (he : x*u+X=A) (hxy : x<y) (h₁ : x*u<y*v) (h₂ : y*v<A)
    (ht : (heightThreshold (1/1000):ℝ) ≤ L A/2)
    (h₃ : (radical A)^1000 * X^4100 ≤ A^499) :
    (A≤(y+1)*X ∧ u=v) ∨
      (v<u ∧ X<(y-x)*(u-v) ∧ A^499 < (radical A)^1000 * ((y-x)*(u-v))^4100) := by
  have hx₀ : 0<X := by omega
  have hv₀ : 0<v := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h₁)
  have h₄ : v≤u := by
    by_contra! h
    have h₄ := Nat.mul_le_mul_left x (show u+1≤v by omega)
    rw [mul_add,mul_one] at h₄
    have := Nat.mul_le_mul_right v hxy.le
    omega
  rcases h₄.eq_or_lt with rfl|h
  · have hv : v≤X := by
      have := Nat.mul_le_mul_right v (show x+1≤y by omega)
      rw [add_mul,one_mul] at this
      omega
    have h₅ := Nat.mul_le_mul hxy.le hv
    exact .inl ⟨by rw [add_mul,one_mul];omega,rfl⟩
  have h₅ : (x+(y-x))*(u-(u-v))+(A-y*v)=A := by
    rw [Nat.add_sub_of_le hxy.le,Nat.sub_sub_self h.le]
    omega
  have h₆ := endpoint_twist hx₀ ha hd he h₅ (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have h₇ := radical_near (show 0<A by omega) (hx.trans (le_max_left ..)) ht h₆
  right
  have h₈ : X<(y-x)*(u-v) := by
    by_contra! h'
    rw [max_eq_left h'] at h₇
    exact h₇.not_ge h₃
  rw [max_eq_right h₈.le] at h₇
  exact ⟨h,h₈,h₇⟩

#print axioms endpoint
end A211384Wide
