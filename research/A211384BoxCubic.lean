import Mathlib.Tactic

/-!
# An abc triple for the split cubic

Set z=HK−H−1. For d=1 use (z+b)^b with b=2H+1 and subtract
b^b(z+1). For d=2 use (z−a)^a(z+b)^b with a=H−1, b=3H+1,
and subtract its value at zero. Squaring the bases makes the
constant term positive for both parities of a. The linear terms
cancel in each difference, giving divisibility by z².
-/

namespace A211384BoxCubic
set_option maxHeartbeats 1600000

private theorem linear {z x y : ℤ} (h : x=y+z) (m : ℕ) :
    z^2 ∣ x^(m+1) - y^(m+1) - (m+1:ℤ)*y^m*z := by
  induction m with
  | zero => rw [h]; simp
  | succ m ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨x*u+(m+1:ℤ)*y^m,?_⟩
    rw [pow_succ x (m+1),pow_succ y (m+1),Nat.cast_succ]
    linear_combination x*hu + (y^(m+1)+(m+1:ℤ)*y^m*z)*h

private theorem d1_mod {z b : ℕ} (hb : 1 ≤ b) :
    z^2 ∣ (z+b)^b - b^b*(z+1) := by
  have h := linear (z:=(z:ℤ)) (x:=(z:ℤ)+b) (y:=(b:ℤ)) (by ring) (b-1)
  have hb' : b-1+1 = b := Nat.sub_add_cancel hb
  have hyp : (b:ℤ)^b = (b:ℤ)^(b-1)*(b:ℤ) := by rw [← pow_succ,hb']
  rw [hb',Nat.cast_sub hb,Nat.cast_one] at h
  obtain ⟨t,ht⟩ := h
  have h₁ : (z:ℤ)^2 ∣ ((z:ℤ)+b)^b-(b:ℤ)^b*(z+1) := by
    refine ⟨t,?_⟩
    linear_combination ht - z*hyp
  by_cases hle : b^b*(z+1) ≤ (z+b)^b
  · apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hle]
    push_cast
    exact h₁
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]


theorem d2_mod {z a b x : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : x+a=z) :
    z^2 ∣ (x^a*(z+b)^b)^2-(a^a*b^b)^2 := by
  have h₁ : (z:ℤ)^2 ∣ (x:ℤ)^a-(-(a:ℤ))^a*(1-z) := by
    have hx' : (x:ℤ) = -(a:ℤ)+z := by omega
    obtain ⟨u,hu⟩ := linear hx' (a-1)
    have he : (-(a:ℤ))^a = (-(a:ℤ))^(a-1)*(-(a:ℤ)) := by rw [← pow_succ,Nat.sub_add_cancel ha]
    rw [Nat.sub_add_cancel ha,Nat.cast_sub ha,Nat.cast_one] at hu
    exact ⟨u,by linear_combination hu + z*he⟩
  have h₂ : (z:ℤ)^2 ∣ ((z:ℤ)+b)^b-(b:ℤ)^b*(z+1) := by
    obtain ⟨u,hu⟩ := linear (z:=(z:ℤ)) (x:=(z:ℤ)+b) (y:=(b:ℤ)) (by ring) (b-1)
    have he : (b:ℤ)^b = (b:ℤ)^(b-1)*(b:ℤ) := by rw [← pow_succ,Nat.sub_add_cancel hb]
    rw [Nat.sub_add_cancel hb,Nat.cast_sub hb,Nat.cast_one] at hu
    exact ⟨u,by linear_combination hu - z*he⟩
  have h₃ : (z:ℤ)^2 ∣ (x:ℤ)^a*((z:ℤ)+b)^b-(-(a:ℤ))^a*(b:ℤ)^b := by
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    refine ⟨u*((z:ℤ)+b)^b + (-(a:ℤ))^a*(1-z)*v-(-(a:ℤ))^a*(b:ℤ)^b,?_⟩
    linear_combination ((z:ℤ)+b)^b*hu + (-(a:ℤ))^a*(1-z)*hv
  have h₄ := dvd_mul_of_dvd_left h₃ ((x:ℤ)^a*((z:ℤ)+b)^b+(-(a:ℤ))^a*(b:ℤ)^b)
  rw [mul_comm (_-_) (_+_),← sq_sub_sq,mul_pow ((-(a:ℤ))^a),← pow_mul,mul_comm a 2,pow_mul,neg_sq,← pow_mul,
    mul_comm 2 a,pow_mul,← mul_pow] at h₄
  by_cases hle : (a^a*b^b)^2 ≤ (x^a*(z+b)^b)^2
  · apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hle]
    push_cast
    exact h₄
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]



private theorem linear_lb {z b : ℕ} (hz : 0 < z) (hb : 0 < b) (n : ℕ) :
    b^(n+1)+((n+1)*b^n)*z ≤ (z+b)^(n+1) ∧
    (0 < n → b^(n+1)+((n+1)*b^n)*z < (z+b)^(n+1)) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have hm := Nat.mul_le_mul_right (z+b) ih.1
    rw [← pow_succ] at hm
    have he : b^(n+1+1)+((n+1+1)*b^(n+1))*z + (n+1)*b^n*z^2 =
        (b^(n+1)+((n+1)*b^n)*z)*(z+b) := by ring
    have hp : 0 < (n+1)*b^n*z^2 := by positivity
    exact ⟨by omega,fun _ => by omega⟩

private theorem d1_lt {z b : ℕ} (hz : 0 < z) (hb : 2 ≤ b) :
    b^b*(z+1) < (z+b)^b := by
  have h := (linear_lb hz (by omega : 0 < b) (b-1)).2 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  rw [mul_add,mul_one,add_comm]
  have he : b*b^(b-1)=b^b := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rwa [he] at h

private theorem aux_bound {z K A C H V n M : ℕ}
    (hz : K ≤ z) (ha : 0 < A) (hac : A < C)
    (hc : K^n ≤ C) (hc' : C ≤ M*K^n) (hm : 0 < M)
    (hn : 3 ≤ n) (hn' : n ≤ 8*H)
    (hm' : M ≤ (10*H)^(100*H^2))
    (hd : z^2 ∣ C-A)
    (hd' : A*z^2*C ∣ M*V^n)
    (hg : A.gcd C ≤ M) :
    ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ M*V^n*N ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤8*H ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤(10*H)^(100*H^2) := by
  obtain ⟨N,hN⟩ := hd
  have hn₀ : 0 < N := Nat.pos_of_mul_pos_left (show 0 < z^2*N by omega)
  have h₀ : A+z^2*N = C := by omega
  have hg' : A.gcd (z^2*N) ≤ M := by
    have hx : A.gcd (z^2*N) ∣ C := h₀ ▸ dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left C ha)
      (Nat.dvd_gcd (Nat.gcd_dvd_left ..) hx)).trans hg
  refine ⟨A,z^2*N,C,M,N,n,ha,by omega,h₀,hg',?_,hm,hn₀,hn,hn',hc',hc,?_,hm'⟩
  · rw [show A*(z^2*N)*C=A*z^2*C*N by ring]
    exact Nat.mul_dvd_mul hd' dvd_rfl
  rw [mul_comm]
  exact (Nat.mul_le_mul_right N (Nat.pow_le_pow_left hz 2)).trans (by omega)

private theorem d1_gcd {x b t : ℕ} (hb : 0 < b) (ht : 0 < t) : (b^b*x).gcd ((x+t)^b) ≤ b^b*t^b := by
  let g := (b^b*x).gcd ((x+t)^b)
  have hx : g ∣ b^b*x := Nat.gcd_dvd_left ..
  have hy : g ∣ (x+t)^b := Nat.gcd_dvd_right ..
  have h₀ : b^b*x ∣ b^b*((x+t)^b-t^b) := by
    apply Nat.mul_dvd_mul_left
    apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) _)).mp
    apply Nat.ModEq.pow
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  have h₁ := hx.trans h₀
  have h₂ := dvd_mul_of_dvd_right hy (b^b)
  have h₃ : g ∣ b^b*t^b := by
    apply (Nat.dvd_add_right h₁).mp
    rw [← mul_add,Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)]
    exact h₂
  exact Nat.le_of_dvd (by positivity) h₃


private theorem one {K H V : ℕ} (hk : 4 ≤ K) (hh : 2 ≤ H)
    (hv : V=(H*K-(H+1))*((K-1)*(K+1))) :
    ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ M*V^n*N ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤8*H ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤(10*H)^(100*H^2) := by
  let z := H*K-(H+1)
  let b := 2*H+1
  have hz : K ≤ z := by
    unfold z
    have hp : H+1+K ≤ H*K := by nlinarith
    omega
  have hz₀ : 0 < z := by omega
  have hb : 3 ≤ b := by unfold b; omega
  have hb' : b ≤ 3*H := by unfold b; omega
  have h₁ : z+1 = H*(K-1) := by unfold z; rw [Nat.mul_sub,mul_one]; omega
  have h₂ : z+b = H*(K+1) := by unfold z b; rw [mul_add,mul_one]; omega
  let A := b^b*(z+1)
  let C := (z+b)^b
  let M := b^b*H*H^b*(2*H)^b
  have hm : 0 < M := by unfold M; positivity
  have hm' : M ≤ (10*H)^(100*H^2) := by
    calc
      M ≤ (10*H)^b*(10*H)*(10*H)^b*(10*H)^b := by unfold M; gcongr <;> omega
      _ = (10*H)^(b+1+b+b) := by ring
      _ ≤ (10*H)^(100*H^2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have he : (2*H)^b ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hg : A.gcd C ≤ M := by
    have h := d1_gcd (x:=z+1) (by omega : 0 < b) (by omega : 0 < 2*H)
    rw [show z+1+2*H=z+b by unfold b; omega] at h
    apply h.trans
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_right (b^b) (by omega : 0 < H)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : C ≤ M*K^b := by
    apply le_trans _ (Nat.mul_le_mul_right _ he)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hc' : K^b ≤ C := Nat.pow_le_pow_left (by omega) _
  refine aux_bound (V:=V) (A:=A) (C:=C) hz (by unfold A; positivity) (d1_lt hz₀ (by omega))
    hc' hc hm hb (by omega) hm' (d1_mod (by omega)) ?_ hg
  unfold A C M
  change V=z*((K-1)*(K+1)) at hv
  rw [h₁,h₂,hv,mul_pow H (K+1),mul_pow z,mul_pow (K-1)]
  have hu := Nat.pow_dvd_pow z (show 2 ≤ b by omega)
  have ht := dvd_pow_self (K-1) (show b ≠ 0 by omega)
  have hf := Nat.mul_dvd_mul hu (Nat.mul_dvd_mul ht (dvd_refl ((K+1)^b)))
  apply dvd_trans _ (Nat.mul_dvd_mul (dvd_refl _) hf)
  rw [show b^b*(H*(K-1))*z^2*(H^b*(K+1)^b)=
    (b^b*H*H^b)*(z^2*((K-1)*(K+1)^b)) by ring]
  exact Nat.mul_dvd_mul (dvd_mul_right ..) dvd_rfl


private theorem two {K H V : ℕ} (hk : 4 ≤ K) (hh : 2 ≤ H)
    (hv : V*2^2=(H*K-(H+1))*((K-2)*(K+2))) :
    ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ M*V^n*N ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤8*H ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤(10*H)^(100*H^2) := by
  let z := H*K-(H+1)
  let a := H-1
  let b := 3*H+1
  let x := H*(K-2)
  let n := (a+b)*2
  have hn : n=8*H := by unfold n a b; omega
  have hz : K ≤ z := by
    unfold z
    have hp : H+1+K ≤ H*K := by nlinarith
    omega
  have hz₀ : 0 < z := by omega
  have ha : 1 ≤ a := by unfold a; omega
  have ha' : a < H := by unfold a; omega
  have hb : 3 ≤ b := by unfold b; omega
  have hb' : b ≤ 4*H := by unfold b; omega
  have hm₀ := Nat.mul_le_mul_left H hk
  have hx : x+a=z := by unfold x a z; rw [Nat.mul_sub]; omega
  have hy : z+b=H*(K+2) := by unfold z b; rw [mul_add]; omega
  have hx₀ : K ≤ x := by unfold x; have := Nat.mul_le_mul_right (K-2) hh; omega
  have hx₁ : H ≤ x := Nat.le_mul_of_pos_right H (by omega)
  let A := (a^a*b^b)^2
  let C := (x^a*(z+b)^b)^2
  let M := A*H^n*(2^2)^n*(2*H)^n
  have ha₀ : 0 < A := by unfold A; positivity
  have hm : 0 < M := by unfold M; positivity
  have hm' : M ≤ (10*H)^(100*H^2) := by
    calc
      M ≤ ((10*H)^a*(10*H)^b)^2*(10*H)^n*(10*H)^n*(10*H)^n := by unfold M A; gcongr <;> omega
      _ = (10*H)^(n+n+n+n) := by unfold n; ring
      _ ≤ (10*H)^(100*H^2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have he : (2*H)^n ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hg : A.gcd C ≤ M := by
    have hdiv : A ∣ M := by unfold M; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    exact Nat.le_of_dvd hm ((Nat.gcd_dvd_left ..).trans hdiv)
  have hc : C ≤ M*K^n := by
    apply le_trans _ (Nat.mul_le_mul_right _ he)
    rw [← mul_pow,show n=(a+b)*2 from rfl,pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left (by nlinarith) _)
      (Nat.pow_le_pow_left (by nlinarith) _)) _
  have hc' : K^n ≤ C := by
    rw [show n=(a+b)*2 from rfl,pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hx₀ _)
      (Nat.pow_le_pow_left (by omega) _)) _
  have hac : A < C := by
    apply Nat.pow_lt_pow_left _ (by decide)
    apply Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (show a < x by omega) (by omega : a≠0))
      (Nat.pow_le_pow_left (by omega : b ≤ z+b) _) (by positivity)
  refine aux_bound (V:=V) (A:=A) (C:=C) hz ha₀ hac
    hc' hc hm (by omega) (by omega) hm' (d2_mod ha (by omega) hx) ?_ hg
  change V*2^2=z*((K-2)*(K+2)) at hv
  have heq : C=H^n*((K-2)^(a*2)*(K+2)^(b*2)) := by
    unfold C x n
    rw [hy,mul_pow H (K-2),mul_pow H (K+2),pow_mul,pow_add,pow_mul,pow_mul]
    ring
  have h₃ : z^2*((K-2)^(a*2)*(K+2)^(b*2)) ∣ (V*2^2)^n := by
    rw [hv,mul_pow z,mul_pow (K-2)]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.mul_dvd_mul
      (Nat.pow_dvd_pow _ (by unfold n; omega)) (Nat.pow_dvd_pow _ (by unfold n; omega)))
  rw [heq,show A*z^2*(H^n*((K-2)^(a*2)*(K+2)^(b*2))) =
    A*H^n*(z^2*((K-2)^(a*2)*(K+2)^(b*2))) by ring]
  apply dvd_trans (Nat.mul_dvd_mul_left _ h₃)
  unfold M
  rw [mul_pow V,show A*H^n*(2^2)^n*(2*H)^n*V^n=
    A*H^n*(V^n*(2^2)^n)*(2*H)^n by ring]
  exact dvd_mul_right ..

theorem triple {K H d V : ℕ} (hk : 4 ≤ K) (hh : 2 ≤ H) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hv : V*d^2=(H*K-(H+1))*((K-d)*(K+d))) :
    ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ M*V^n*N ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤8*H ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤(10*H)^(100*H^2) := by
  rcases show d=1 ∨ d=2 by omega with rfl|rfl
  · exact one hk hh (by simpa using hv)
  exact two hk hh hv

end A211384BoxCubic
