import Mathlib.Tactic

/-!
# A small-gcd additive triple for a binary cubic

The Hessian and Jacobian identity converts a value of a separable
depressed cubic at a primitive pair into an additive triple. The gcd
bound is uniform in the pair, by elimination with the partial derivative.
-/

namespace A211384ABC.Hessian
set_option maxHeartbeats 2500000

variable {a b c u v : ℤ} {M T : ℕ}

def form (a b c u v : ℤ) := a*u^3+b*u*v^2+c*v^3
def disc (a b c : ℤ) := 4*b^3+27*a*c^2
def hess (a b c u v : ℤ) := b^2*v^2-3*a*b*u^2-9*a*c*u*v
def jac (a b c u v : ℤ) :=
  -27*a^2*c*u^3+18*a*b^2*u^2*v+27*a*b*c*u*v^2+(2*b^3+27*a*c^2)*v^3

theorem identity :
    4*hess a b c u v^3 + 27*a*disc a b c*form a b c u v^2 = jac a b c u v^2 := by
  unfold form disc hess jac
  ring

private theorem eliminate {d : ℤ} (hf : d ∣ form a b c u v) (hh : d ∣ hess a b c u v) :
    d ∣ disc a b c ^ 2 * v^8 := by
  let f := form a b c u v
  let w := 3*a*u^2+b*v^2
  have h₀ : d ∣ w^2 := by
    rw [show w^2 = hess a b c u v * v^2 + f*(9*a*u) by unfold w hess f form; ring]
    exact dvd_add (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hf _)
  let k := 4*b^2*v^2+3*a*(2*b*u-3*c*v)*u
  let l := 9*a*(2*b*u-3*c*v)
  have he : disc a b c * v^4 = k*w-f*l := by
    unfold disc k w f form l
    ring
  rw [show disc a b c ^2 * v^8 = (disc a b c * v^4)^2 by ring,he,
    show (k*w-f*l)^2 = k^2*w^2+f*(f*l^2-2*k*w*l) by ring]
  exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_left hf _)

theorem primitive (hg : IsCoprime u v) :
    (hess a b c u v).natAbs.gcd (form a b c u v).natAbs ∣
      (disc a b c).natAbs^2 * a.natAbs^4 := by
  let d := ((hess a b c u v).natAbs.gcd (form a b c u v).natAbs : ℤ)
  have hf : d ∣ form a b c u v :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
  have hh : d ∣ hess a b c u v :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))
  have h₀ := eliminate hf hh
  let x := a*u^3
  let y := -(b*u+c*v)*v^2
  have h₁ : d ∣ x-y := by rwa [show x-y = form a b c u v by unfold x y form; ring]
  have h₂ : d ∣ disc a b c^2 * a^4 * u^12 := by
    rw [show disc a b c^2 * a^4 * u^12 =
      disc a b c^2*v^8*(b*u+c*v)^4+(x-y)*(disc a b c^2*((x+y)*(x^2+y^2))) by
        unfold x y;ring]
    exact dvd_add (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _)
  have h₃ : d ∣ disc a b c^2 * a^4 * v^8 := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left h₀ _
  obtain ⟨r,s,hs⟩ := (show IsCoprime (u^12) (v^8) from hg.pow)
  have h₄ : d ∣ disc a b c^2 * a^4 := by
    rw [← mul_one (disc a b c^2 * a^4),←hs,mul_add,mul_left_comm _ r, mul_left_comm _ s]
    exact dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₃ _)
  have h₅ := Int.natAbs_dvd_natAbs.mpr h₄
  rwa [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,show d.natAbs =
    (hess a b c u v).natAbs.gcd (form a b c u v).natAbs from Int.natAbs_natCast _] at h₅

private theorem scale_gcd {x y k m n : ℕ} (hx : k ∣ m*x^3) (hy : k ∣ n*y^2) :
    k ∣ m*n*(x.gcd y)^3 := by
  have hg : k ∣ (m*n*x^3).gcd (m*n*y^3) := by
    apply Nat.dvd_gcd
    · rw [mul_right_comm]
      exact dvd_mul_of_dvd_left hx _
    rw [mul_assoc, pow_succ y 2, ←mul_assoc n]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hy _) _
  rw [Nat.gcd_mul_left] at hg
  by_cases h : x.gcd y = 0
  · simp [h]
  have h₀ : 0 < x.gcd y := Nat.pos_of_ne_zero h
  have h₁ := (Nat.coprime_div_gcd_div_gcd h₀).pow 3 3
  have h₂ : (x^3).gcd (y^3) = (x.gcd y)^3 := by
    have h₃ := Nat.gcd_mul_left ((x.gcd y)^3) ((x/x.gcd y)^3) ((y/x.gcd y)^3)
    rw [h₁.gcd_eq_one, mul_one, ←mul_pow, ←mul_pow,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)] at h₃
    exact h₃
  rwa [h₂] at hg

private theorem size_disc (hm : 100≤M)
    (ha : a.natAbs≤M) (hb : b.natAbs≤M) (hc : c.natAbs≤M) :
    (disc a b c).natAbs ≤ M^4 := by
  refine (Int.natAbs_add_le ..).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  norm_num
  calc
    _ ≤ 4*M^3+27*M*M^2 := by gcongr
    _ = 31*M^3 := by ring
    _ ≤ M^4 := by rw [pow_succ' M 3];gcongr;omega

private theorem size_hess (hm : 100≤M)
    (ha : a.natAbs≤M) (hb : b.natAbs≤M) (hc : c.natAbs≤M)
    (hu : u.natAbs≤T) (hv : v.natAbs≤T) :
    (hess a b c u v).natAbs ≤ M^3*T^2 := by
  refine (Int.natAbs_sub_le ..).trans ((Nat.add_le_add_right (Int.natAbs_sub_le ..) _).trans ?_)
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  norm_num
  calc
    _ ≤ M^2*T^2+3*M*M*T^2+9*M*M*T*T := by gcongr
    _ = 13*(M^2*T^2) := by ring
    _ ≤ M^3*T^2 := by rw [pow_succ' M 2,mul_assoc];gcongr;omega

private theorem size_jac (hm : 100≤M)
    (ha : a.natAbs≤M) (hb : b.natAbs≤M) (hc : c.natAbs≤M)
    (hu : u.natAbs≤T) (hv : v.natAbs≤T) :
    (jac a b c u v).natAbs ≤ M^5*T^3 := by
  unfold jac
  refine (Int.natAbs_add_le ..).trans ?_
  refine (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le ..) _) _).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg]
  have h := Int.natAbs_add_le (2*b^3) (27*a*c^2)
  simp only [Int.natAbs_mul,Int.natAbs_pow] at h
  norm_num at h ⊢
  have h' := h.trans (show _ ≤ 2*M^3+27*M*M^2 by gcongr)
  calc
    _ ≤ 27*M^2*M*T^3+18*M*M^2*T^2*T+27*M*M*M*T*T^2+(2*M^3+27*M*M^2)*T^3 := by gcongr
    _ = 101*(M^3*T^3) := by ring
    _ ≤ M^5*T^3 := by
      rw [show M^5*T^3=M^2*(M^3*T^3) by ring]
      exact Nat.mul_le_mul_right _ ((by decide : 101≤100^2).trans (Nat.pow_le_pow_left hm _))

private theorem arrange {x y z : ℤ} {g : ℕ} (he : x+y=z) (hy : 0<y.natAbs)
    (h₀ : g < y.natAbs) (hg : x.natAbs.gcd y.natAbs ≤ g) :
    ∃ A B C : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B ≤ g ∧
      A*B*C=x.natAbs*y.natAbs*z.natAbs ∧ y.natAbs≤C := by
  have h₁ : x.natAbs+y.natAbs=z.natAbs ∨ x.natAbs+z.natAbs=y.natAbs ∨
      y.natAbs+z.natAbs=x.natAbs := by omega
  have hx : 0<x.natAbs := by
    by_contra! hn
    rw [show x.natAbs=0 by omega,Nat.gcd_zero_left] at hg
    omega
  have hz : 0<z.natAbs := by
    by_contra! hn
    rw [show x.natAbs=y.natAbs by omega,Nat.gcd_self] at hg
    omega
  rcases h₁ with h|h|h
  · exact ⟨_,_,_,hx,hy,h,hg,rfl,by omega⟩
  · rw [←h,Nat.gcd_self_add_right] at hg
    exact ⟨_,_,_,hx,hz,h,hg,by ring,le_rfl⟩
  rw [←h,Nat.gcd_comm,Nat.gcd_self_add_right] at hg
  exact ⟨_,_,_,hy,hz,h,hg,by ring,by omega⟩

theorem triple (ha : a≠0) (hΔ : 4*b^3+27*a*c^2≠0) (hg : IsCoprime u v)
    (hm : 100≤M) (_ht : 0<T) (ha' : a.natAbs≤M) (hb' : b.natAbs≤M)
    (hc' : c.natAbs≤M) (hu : u.natAbs≤T) (hv : v.natAbs≤T)
    (hf : M^100 < (a*u^3+b*u*v^2+c*v^3).natAbs) :
    let F := (a*u^3+b*u*v^2+c*v^3).natAbs
    ∃ A B C N : ℕ, 0<A ∧ 0<B ∧ 0<N ∧ A+B=C ∧ A.gcd B ≤ M^100 ∧
      A*B*C ∣ N^3*F^2 ∧ N≤M^100*T^5 ∧ F^2≤C := by
  let S := (hess a b c u v).natAbs
  let J := (jac a b c u v).natAbs
  let n := 27*a.natAbs*(disc a b c).natAbs
  change M^100 < (form a b c u v).natAbs at hf
  let F := (form a b c u v).natAbs
  have hm' : 0 < M := by omega
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr ha))
      (Int.natAbs_pos.mpr (show disc a b c ≠ 0 from hΔ))
  have hn' : n ≤ M^6 := calc
    n ≤ M*M*M^4 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) ha') (size_disc hm ha' hb' hc')
    _ = _ := by ring
  have h₀ : S.gcd F ≤ M^12 := calc
    _ ≤ (disc a b c).natAbs^2 * a.natAbs^4 := Nat.le_of_dvd
      (Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr (show disc a b c≠0 from hΔ)) _)
        (pow_pos (Int.natAbs_pos.mpr ha) _)) (primitive hg)
    _ ≤ (M^4)^2*M^4 := Nat.mul_le_mul (Nat.pow_le_pow_left (size_disc hm ha' hb' hc') _)
      (Nat.pow_le_pow_left ha' _)
    _ = _ := by ring
  have h₁ : (4*S^3).gcd (n*F^2) ≤ M^100 := calc
    _ ≤ 4*n*(S.gcd F)^3 := Nat.le_of_dvd
      (Nat.mul_pos (Nat.mul_pos (by decide) hn)
        (pow_pos (Nat.gcd_pos_of_pos_right _ (by exact lt_of_le_of_lt (Nat.zero_le _) hf)) _))
      (scale_gcd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
    _ ≤ M*M^6*(M^12)^3 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hn')
      (Nat.pow_le_pow_left h₀ _)
    _ = M^43 := by ring
    _ ≤ M^100 := Nat.pow_le_pow_right hm' (by decide)
  have h₂ : F^2 ≤ n*F^2 := Nat.le_mul_of_pos_left _ hn
  have h₃ : M^100 < n*F^2 := lt_of_lt_of_le hf
    ((Nat.le_self_pow (by decide : 2≠0) F).trans h₂)
  have h₄ : ∃ A B C : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B ≤ M^100 ∧
      A*B*C=4*S^3*(n*F^2)*J^2 ∧ n*F^2≤C := by
    have h := @identity a b c u v
    have hx : (4*hess a b c u v^3).natAbs=4*S^3 := by
      rw [Int.natAbs_mul,Int.natAbs_pow];rfl
    have hy : (27*a*disc a b c*form a b c u v^2).natAbs=n*F^2 := by
      simp only [Int.natAbs_mul,Int.natAbs_pow];rfl
    have hz : (jac a b c u v^2).natAbs=J^2 := Int.natAbs_pow ..
    have he := arrange h (by rw [hy];omega) (g:=M^100) (by rw [hy];exact h₃)
      (by rw [hx,hy];exact h₁)
    rwa [hx,hy,hz] at he
  obtain ⟨A,B,C,hA,hB,hE,hg',hP,hC⟩ := h₄
  have hP₀ : 0<4*S^3*(n*F^2)*J^2 :=
    hP ▸ Nat.mul_pos (Nat.mul_pos hA hB) (by omega : 0<C)
  have hN : 0 < 4*n*S*J := by
    by_contra! h
    rcases Nat.eq_zero_of_le_zero h |> Nat.mul_eq_zero.mp with h|h
    · rcases Nat.mul_eq_zero.mp h with h|h
      · omega
      simp [h] at hP₀
    simp [h] at hP₀
  refine ⟨A,B,C,4*n*S*J,hA,hB,hN,hE,hg',?_,?_,h₂.trans hC⟩
  · exact ⟨4^2*n^2*J,by rw [hP];unfold F form;ring⟩
  calc
    _ ≤ M*M^6*(M^3*T^2)*(M^5*T^3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hn')
        (size_hess hm ha' hb' hc' hu hv)) (size_jac hm ha' hb' hc' hu hv)
    _ = M^15*T^5 := by ring
    _ ≤ M^100*T^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm' (by decide))

#print axioms triple

end A211384ABC.Hessian
