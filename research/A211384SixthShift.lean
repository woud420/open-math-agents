import A211384SixthLogarithm

/-!
# No equality for the shifted cross powers

Equality would force H ∣ 2 n^(2m+1) (n²−2m²), by squaring then reducing
modulo H². The resulting integer is nonzero and bounded in terms of
the two shifts alone.
-/

namespace A211384ABC.Twisted
set_option maxHeartbeats 2600000

private theorem expand {R : Type*} [CommRing R] {h : R} (hh : h^2=0)
    (x a : R) (n : ℕ) :
    x*(x+h*a)^n=x^n*(x+h*(n:R)*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,←mul_assoc,ih]
    push_cast
    linear_combination x^n*(n:R)*a^2*hh

private theorem first_order {R : Type*} [CommRing R] {h : R} (hh : h^2=0)
    (z : R) (m n : ℕ)
    (e : ((1+(z-1)*h)*(h+1))^(2*n)*((m:R)*h-n)^(2*m)=
      ((1+z*h)*(h-1))^(2*n)*((m:R)*h+n)^(2*m)) :
    h*(2*(n:R)*(n:R)^(2*m)*((n:R)^2-2*(m:R)^2))=0 := by
  have h₁ : ((1+(z-1)*h)*(h+1))^2=1+h*(2*z) := by
    linear_combination ((z-1)^2*h^2+2*z*(z-1)*h+z^2+2*(z-1))*hh
  have h₂ : ((1+z*h)*(h-1))^2=1+h*(2*(z-1)) := by
    linear_combination (z^2*h^2-2*z*(z-1)*h+(z-1)^2-2*z)*hh
  have h₃ : ((m:R)*h-n)^2=(n:R)^2+h*(-2*m*n) := by
    linear_combination (m:R)^2*hh
  have h₄ : ((m:R)*h+n)^2=(n:R)^2+h*(2*m*n) := by
    linear_combination (m:R)^2*hh
  have he := congrArg (fun t => (n:R)^2*t) e
  simp only [pow_mul,h₁,h₂,h₃,h₄] at he
  have h₅ := expand hh 1 (2*z) n
  have h₆ := expand hh 1 (2*(z-1)) n
  simp only [one_mul,one_pow] at h₅ h₆
  rw [h₅,h₆,mul_left_comm,mul_left_comm _ ((1:R)+h*n*(2*(z-1))),
    expand hh,expand hh] at he
  rw [pow_mul]
  linear_combination he + ((n:R)^2)^m*(2*z-1)*4*(n:R)^2*(m:R)^2*hh

private theorem not_square {n m : ℕ} (hm : 0 < m) :
    (n:ℤ)^2-2*(m:ℤ)^2≠0 := by
  intro h
  have hp : n^2=2*m^2 := by exact_mod_cast sub_eq_zero.mp h
  have h₁ := congrArg (fun t : ℕ => t.factorization 2) hp
  rw [Nat.factorization_pow,Nat.factorization_mul (by decide) (pow_pos hm 2).ne',
    Nat.factorization_pow,Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two] at h₁
  simp only [Finsupp.smul_apply,smul_eq_mul] at h₁
  omega

private theorem modular {H X n m : ℕ}
    (he : ((1+((X:ℤ)-1)*H)*((H:ℤ)+1))^(2*n)*((m:ℤ)*H-n)^(2*m)=
      ((1+(X:ℤ)*H)*((H:ℤ)-1))^(2*n)*((m:ℤ)*H+n)^(2*m))
    (hh : 0<H) :
    (H:ℤ) ∣ 2*(n:ℤ)*(n:ℤ)^(2*m)*((n:ℤ)^2-2*(m:ℤ)^2) := by
  have h₀ : (H:ZMod (H^2))^2=0 := by
    rw [←Nat.cast_pow,ZMod.natCast_self]
  have h₁ := congrArg (fun t : ℤ => (t:ZMod (H^2))) he
  push_cast at h₁
  have h₂ := first_order h₀ (X:ZMod (H^2)) m n h₁
  have h₃ : ((H^2:ℕ):ℤ) ∣ (H:ℤ)*(2*(n:ℤ)*(n:ℤ)^(2*m)*((n:ℤ)^2-2*(m:ℤ)^2)) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h₂
  rw [Nat.cast_pow,sq] at h₃
  exact (mul_dvd_mul_iff_left (by positivity : (H:ℤ)≠0)).mp h₃

private theorem exclusion {H T n m : ℕ}
    (hh : (2*T)^(2*T+4)<H)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T)
    (hd : (H:ℤ) ∣ 2*(n:ℤ)*(n:ℤ)^(2*m)*((n:ℤ)^2-2*(m:ℤ)^2)) : False := by
  have h₀ := Int.le_of_dvd
    (abs_pos.mpr (mul_ne_zero (by positivity : 2*(n:ℤ)*(n:ℤ)^(2*m)≠0) (not_square hm)))
    ((dvd_abs _ _).mpr hd)
  have ht : 0<T := hm.trans_le hm'
  have h₁ : |(n:ℤ)^2-2*(m:ℤ)^2| ≤ 3*(T:ℤ)^2 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0≤(n:ℤ)^2),
      abs_of_nonneg (by positivity : 0≤2*(m:ℤ)^2)]
    have h₂ : (n:ℤ)^2 ≤ (T:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hn' 2
    have h₃ : (m:ℤ)^2 ≤ (T:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hm' 2
    linarith
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*(n:ℤ)*(n:ℤ)^(2*m))] at h₀
  have h₂ : H ≤ 2*n*n^(2*m)*(3*T^2) := by
    exact_mod_cast h₀.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  apply hh.not_ge
  calc
    _ ≤ 2*T*T^(2*T)*(3*T^2) := h₂.trans (by gcongr)
    _ = 6*T^3*T^(2*T) := by ring
    _ ≤ (2*T)^4*(2*T)^(2*T) := by
      have h₃ : 6*T^3≤(2*T)^4 := by
        nlinarith only [Nat.pow_le_pow_right ht (by decide : 3≤4),Nat.zero_le (T^3)]
      exact Nat.mul_le_mul h₃ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [←pow_add,add_comm]

theorem shift_ne {H X D A B c f T n m : ℕ}
    (p : Twisted H X D A B c f)
    (hh : (2*T)^(2*T+4)<H)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T) :
    (A*c^6)^n*(m*H-n)^m ≠ (B*f^6)^n*(m*H+n)^m := by
  intro he
  have hh₀ := p.hh
  have hx := p.pos.1
  have ht : 0<T := hn.trans_le hn'
  have ht' := (Nat.le_self_pow (by omega : 2*T+4≠0) (2*T)).trans hh.le
  have hs : n ≤ m*H := le_trans (by omega : n≤H) (Nat.le_mul_of_pos_left H hm)
  have h₁ : D*(((X-1)*H+1)*(H+1))=(H-1)*(H+1)*(A*c^6) := by
    rw [←mul_assoc,p.hu]
    ring
  have h₂ : D*((X*H+1)*(H-1))=(H-1)*(H+1)*(B*f^6) := by
    rw [←mul_assoc,p.hv]
    ring
  have h₃ : (((X-1)*H+1)*(H+1))^n*(m*H-n)^m =
      ((X*H+1)*(H-1))^n*(m*H+n)^m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos p.hd n)
    rw [←mul_assoc,←mul_pow,h₁,←mul_assoc (D^n),←mul_pow,h₂,mul_pow ((H-1)*(H+1)),
      mul_pow ((H-1)*(H+1)),mul_assoc (((H-1)*(H+1))^n),mul_assoc (((H-1)*(H+1))^n),he]
  have h₄ := congrArg (·^2) h₃
  rw [mul_pow _ _ 2,mul_pow _ _ 2,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    mul_comm n 2,mul_comm m 2] at h₄
  apply exclusion hh hn hm hn' hm'
  apply modular (X:=X) _ (by omega)
  have h₅ := congrArg (fun t : ℕ => (t:ℤ)) h₄
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (by omega : 1≤X)] at h₅
  push_cast [Nat.cast_sub (by omega : 1≤H),Nat.cast_sub hs] at h₅
  rw [add_comm (1:ℤ) ((((X:ℤ)-1)*H)),add_comm (1:ℤ) ((X:ℤ)*H)]
  exact h₅

end A211384ABC.Twisted
