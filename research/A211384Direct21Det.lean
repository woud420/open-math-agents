import A211384Direct21Record

/-!
# A determinant dichotomy without quotient alignment

Let kp and de have adjacent term values and a(p)=a(dj)+1.
Write X=a(kj), Y=a(dj), D=a(e)−X, U=Q_k(p), L=Q_d(e).
Then U+u−v−LD = LX−UY, where u,v encode the orientation.
A nonzero right side costs at least gcd(LX,UY). If it is zero,
coprimality and the strict increase between kdj and kp force
both quotient equalities.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {L K D b e j w r s z c : ℕ}

private theorem exact_case (hu : U.Coprime L) (hx : 0<X) (hy : 0<Y) (ht : U*Y=L*X)
    (hz : B*Y=K*X) (hi : B*Y<U*(Y+1)) (h₃ : 0 < B) : B=U ∧ K=L := by
  have h₂ : U∣B := by
    have h₄ := congrArg (fun z => z*L) hz
    have h₅ : B*L*Y=K*U*Y := by
      calc
        _ = B*Y*L := by ring
        _ = K*X*L := h₄
        _ = K*(L*X) := by ring
        _ = _ := by rw [←ht,mul_assoc]
    exact hu.dvd_of_dvd_mul_right (by rw [Nat.eq_of_mul_eq_mul_right hy h₅];exact dvd_mul_left ..)
  obtain ⟨w,hw⟩ := h₂
  have h₄ : 0<w := Nat.pos_of_mul_pos_left (hw ▸ h₃)
  have h₅ : w*Y<Y+1 := Nat.lt_of_mul_lt_mul_left
    (by rw [←mul_assoc,←hw];exact hi)
  have h₆ : w=1 := by
    by_contra! hh
    have := Nat.mul_le_mul_right Y (by omega : 2≤w)
    omega
  rw [h₆,mul_one] at hw
  rw [hw,ht] at hz
  exact ⟨hw,Nat.eq_of_mul_eq_mul_right hx hz.symm⟩

private theorem alternatives (he : L*(X+D)+v=U*(Y+1)+u) :
    U*Y=L*X ∨ L*D+v+Nat.gcd (U*Y) (L*X)≤U+u ∨
    U+u+Nat.gcd (U*Y) (L*X)≤L*D+v := by
  rw [mul_add,mul_add,mul_one] at he
  rcases lt_trichotomy (U*Y) (L*X) with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub
      (Nat.gcd_dvd_right (U*Y) (L*X)) (Nat.gcd_dvd_left ..))
    exact .inr (.inl (by omega))
  · exact .inl h
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub
    (Nat.gcd_dvd_left (U*Y) (L*X)) (Nat.gcd_dvd_right ..))
  exact .inr (.inr (by omega))


/-- Common divisor of the two cross products. In particular, it
contains a(j) and gcd(a(kj),a(dj)) as divisors. -/
def factor (k p d j e : ℕ) :=
  Nat.gcd (mult k p*a (d*j)) (mult d e*a (k*j))

theorem factor_base (k p d j e : ℕ) : a j∣factor k p d j e := by
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (term_dvd (dvd_mul_left ..)) _)
    (dvd_mul_of_dvd_right (term_dvd (dvd_mul_left ..)) _)

theorem determinant (hj : 2≤j) (hk : 0<k) (hd : 0<d) (hs : k*j<e)
    (hp : a p=a (d*j)+1) (hu : a (d*e)+v=a (k*p)+u)
    (ho : u=0 ∧ v=1 ∨ u=1 ∧ v=0) :
    (Endpoints k p d j e ∧ mult d (k*j)=mult d e) ∨
    mult d e*(a e-a (k*j))+v+factor k p d j e≤ mult k p+u ∨
    mult k p+u+factor k p d j e≤ mult d e*(a e-a (k*j))+v := by
  have h₀ := hu
  have h₁ : a (d*e)+1=a (k*p) ∨ a (d*e)=a (k*p)+1 := by omega
  have h₂ : (a (k*p)).Coprime (a (d*e)) := by
    rcases h₁ with h|h
    · rw [←h];simp
    rw [h];simp
  have h₃ := increasing hs
  rw [mult_eq d e,mult_eq k p,hp] at h₀
  have h₄ := alternatives (X:=a (k*j)) (D:=a e-a (k*j))
      (Y:=a (d*j)) (L:=mult d e) (U:=mult k p) (v:=v) (u:=u)
      (by rw [Nat.add_sub_of_le h₃.le];exact h₀)
  rcases h₄ with h|h
  · have h₅ : d*j<p := lt_of_not_ge fun hh => by
      have := increasing.monotone hh
      omega
    have h₆ := increasing (Nat.mul_lt_mul_of_pos_left h₅ hk)
    rw [mult_eq k (d*j),mult_eq k p,hp] at h₆
    have h₇ : (mult k p).Coprime (mult d e) :=
      (h₂.of_dvd_left (by rw [mult_eq];exact dvd_mul_right ..)).of_dvd_right
        (by rw [mult_eq];exact dvd_mul_right ..)
    have h₈ := exact_case h₇ (pos _ (Nat.mul_pos hk (by omega : 0 < j)))
      (pos _ (Nat.mul_pos hd (by omega : 0 < j))) h
      (K:=mult d (k*j)) (by rw [←mult_eq,←mult_eq,mul_left_comm]) h₆
      (hk.trans_le (mult_lower (Nat.mul_pos hd (by omega)) k))
    exact .inl ⟨⟨hj,hd,hk,hp,h₈.1,hs,h₁⟩,h₈.2⟩
  exact .inr h

end A211384Direct21
#print axioms A211384Direct21.factor_base
#print axioms A211384Direct21.determinant
