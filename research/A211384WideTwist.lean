import A211384WideCurvature
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The square identity for two nearby divisors

Let x u=A−P and (x+d)(u−D)=A−Q. The discriminant identity
T²−4dDA=(dD+P−Q)²−4dDP, where T=d u+D x, allows an ABC
estimate unless the right side is zero. In that case both AP and AQ
are squares. The integral quotient argument bounds dD by W as
soon as there are two equal positive slopes in a window of width W.
-/

namespace A211384Wide
set_option maxHeartbeats 2300000

def NearSquare (A W : ℕ) : Prop :=
  ∃ m T E : ℕ, 0<m ∧ m≤4*W ∧ 0<T ∧ 0<E ∧ E≤4*W^2 ∧
    (m*A+E=T^2 ∨ T^2+E=m*A)

theorem cancel_square {x y : ℕ} (hx : 0<x) (h : IsSquare (x^2*y)) : IsSquare y := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq ..).mp h
  obtain ⟨z,hz⟩ : x∣r := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (hr ▸ dvd_mul_right ..)
  rw [hz,mul_pow] at hr
  exact (isSquare_iff_exists_sq ..).mpr ⟨z,Nat.eq_of_mul_eq_mul_left (by positivity) hr⟩

theorem paired_square {A m P T d : ℕ} (hm : 0<m) (h : T^2=m*A) (h' : d^2=m*P) :
    IsSquare (A*P) := by
  apply cancel_square hm
  exact (isSquare_iff_exists_sq ..).mpr ⟨T*d,by rw [mul_pow,h,h'];ring⟩

theorem twist {A W x u d D P Q : ℕ}
    (hx : 0<x) (hu : D<u) (hd : 0<d) (hD : 0<D) (hq : Q<P) (hp : P≤W)
    (ha : x*u+P=A) (hb : (x+d)*(u-D)+Q=A) (hc : d*D≤W) :
    NearSquare A W ∨ IsSquare (A*P) ∧ IsSquare (A*Q) := by
  let k := d*D
  let T := d*u+D*x
  let R := k+(P-Q)
  have hk : 0<k := Nat.mul_pos hd hD
  have ht : 0<T := by unfold T; positivity
  have hw : 0<W := by omega
  have h₀ : d*u+Q=x*D+P+k := by
    rw [Nat.mul_sub,add_mul,add_mul] at hb
    have h₀ := Nat.mul_le_mul_left (x+d) hu.le
    rw [add_mul,add_mul] at h₀
    unfold k
    omega
  have h₁ : T^2 + 4*k*P = 4*k*A + R^2 := by
    have hr : d*u = D*x+R := by unfold R;rw [mul_comm D]; omega
    have h₂ : T^2 = 4*k*(x*u)+R^2 := by
      unfold T
      have h₃ : 4*k*(x*u) = 4*(d*u)*(D*x) := by unfold k;ring
      rw [h₃,hr]
      ring
    rw [h₂,←ha]
    ring
  have h₂ : 4*k*P ≤ 4*W^2 := by
    rw [sq,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hp)
  have h₃ : R^2 ≤ 4*W^2 := by
    have hr : R≤2*W := by unfold R k;omega
    exact (Nat.pow_le_pow_left hr 2).trans_eq (by ring)
  rcases lt_trichotomy (4*k*P) (R^2) with h|h|h
  · exact Or.inl ⟨4*k,T,R^2-4*k*P,by positivity,by unfold k;omega,ht,by omega,by omega,
      Or.inl (by omega)⟩
  · have he : T^2 = 4*k*A := by omega
    have hq' : ((k:ℤ)-(P-Q:ℕ)).natAbs ^2 = 4*k*Q := by
      have he' : P=Q+(P-Q) := by omega
      have he'' : 4*k*(Q+(P-Q))=(k+(P-Q))^2 := by rw [←he'];exact h
      have h₀ : (4:ℤ)*k*((Q:ℤ)+(P-Q:ℕ))=(k+(↑(P-Q:ℕ):ℤ))^2 := by exact_mod_cast he''
      have h₁ : (((k:ℤ)-(P-Q:ℕ)).natAbs:ℤ)^2 = 4*k*Q := by
        rw [Int.natCast_natAbs,sq_abs]
        linarith only [h₀]
      exact_mod_cast h₁
    exact Or.inr ⟨paired_square (by positivity) he h.symm,paired_square (by positivity) he hq'⟩
  exact Or.inl ⟨4*k,T,4*k*P-R^2,by positivity,by unfold k;omega,ht,by omega,by omega,
      Or.inr (by omega)⟩

#print axioms twist
end A211384Wide
