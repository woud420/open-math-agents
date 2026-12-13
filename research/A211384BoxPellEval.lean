import Mathlib.Tactic

/-!
# Bounding the gcd at a terminal Pell factor

If a common divisor g occurs, it divides a small factor times the two
linear polynomials P+2c and P+2c−H−1. Evaluating a polynomial F divisible
by g at their integer roots bounds g by the product of those two values
times the same small factor. At H+1−2c our scaled Chebyshev expressions
reduce to 1 modulo H. At −2c their recurrence degenerates to a linear
polynomial times a nonzero power of −c.
-/

namespace A211384BoxPell
set_option maxHeartbeats 1600000

variable {H c d A B P T n g : ℤ}

def coeff (P c : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => P+2*c
  | i+2 => coeff P c i

theorem pair (P c : ℤ) (i : ℕ) :
    (coeff P c i=1 ∧ coeff P c (i+1)=P+2*c) ∨
    (coeff P c i=P+2*c ∧ coeff P c (i+1)=1) := by
  induction i with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ i ih =>
    rw [coeff]
    exact ih.symm.imp And.symm And.symm

theorem mul_pair (P c : ℤ) (i : ℕ) :
    coeff P c i * coeff P c (i+1)=P+2*c := by
  rcases pair P c i with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> rw [h₀,h₁] <;> ring

def f (P c : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i+2 => coeff P c i * f P c (i+1)-c*f P c i

theorem coeff_mod (h : P ≡ T [ZMOD n]) (c : ℤ) (i : ℕ) :
    coeff P c i ≡ coeff T c i [ZMOD n] := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => exact h.add_right _
  | more i ih _ => exact ih

theorem f_mod (h : P ≡ T [ZMOD n]) (c : ℤ) (i : ℕ) :
    f P c i ≡ f T c i [ZMOD n] := by
  induction i using Nat.twoStepInduction with
  | zero | one => rfl
  | more i ih ih' => exact ((coeff_mod h c i).mul ih').sub (ih.mul_left _)

def eval₂ (P c H : ℤ) (i : ℕ) :=
  (c+H+1)*coeff P c i*f P c (i+1)-c*(H+1)*f P c i

theorem eval_mod (h : P ≡ T [ZMOD n]) (c H : ℤ) (i : ℕ) :
    eval₂ P c H i ≡ eval₂ T c H i [ZMOD n] :=
  (((coeff_mod h c i).mul_left _).mul (f_mod h c (i+1))).sub ((f_mod h c i).mul_left _)

private theorem eval_sub (F : ℤ → ℤ) (hf : ∀ t, P ≡ t [ZMOD P-t] → F P ≡ F t [ZMOD P-t])
    (a b : ℤ) (hg : g ∣ F P) (hd : g ∣ n*(P-a)*(P-b)) :
    g ∣ n*F a*F b := by
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp (hf a (Int.modEq_sub ..))
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp (hf b (Int.modEq_sub ..))
  rw [show F a=(P-a)*r+F P by omega,show F b=(P-b)*s+F P by omega]
  have ht := dvd_add (dvd_mul_of_dvd_left hd (r*s))
    (dvd_mul_of_dvd_left hg (n*(F P+(P-a)*r+(P-b)*s)))
  convert ht using 1
  ring

theorem eval_nonzero (hc : c=H*d) (hh : 2 ≤ H) (i : ℕ) :
    f (H+1-2*c) c (i+1) ≠ 0 ∧ eval₂ (H+1-2*c) c H i ≠ 0 := by
  let T := H+1-2*c
  have hc₁ : c ≡ 0 [ZMOD H] := Int.modEq_zero_iff_dvd.mpr ⟨d,hc⟩
  have hT (j : ℕ) : coeff T c j ≡ 1 [ZMOD H] := by
    rcases pair T c j with h|h
    · rw [h.1]
    rw [h.1,show T+2*c=H+1 by unfold T; ring]
    exact Int.modEq_iff_dvd.mpr (by simp)
  have h₁ (j : ℕ) : f T c (j+1) ≡ 1 [ZMOD H] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [f]
      simpa using ((hT j).mul ih).sub (hc₁.mul_right (f T c j))
  have hn (x : ℤ) (hx : x ≡ 1 [ZMOD H]) : x ≠ 0 := by
    intro h
    rw [h] at hx
    have h₂ := Int.le_of_dvd (by decide : (0:ℤ)<1) (Int.modEq_zero_iff_dvd.mp hx.symm)
    omega
  refine ⟨hn _ (h₁ i),hn _ ?_⟩
  have h₂ : c+H+1 ≡ 1 [ZMOD H] := by
    simpa using (hc₁.add (Int.modEq_zero_iff_dvd.mpr (dvd_refl H))).add_right 1
  simpa [eval₂] using ((h₂.mul (hT i)).mul (h₁ i)).sub
    ((hc₁.mul_right (H+1)).mul_right (f T c i))

private theorem degenerate (c : ℤ) (i : ℕ) :
    f (-2*c) c (2*i)=i*(-c)^(i-1) ∧ f (-2*c) c (2*i+1)=(-c)^i ∧
    coeff (-2*c) c (2*i)=1 ∧ coeff (-2*c) c (2*i+1)=0 := by
  induction i with
  | zero => simp [f,coeff]
  | succ i ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih
    rw [show 2*(i+1)=2*i+2 by omega,coeff,show 2*i+2+1=2*i+1+2 by omega,coeff,
      f,f,h₃,h₂,h₁,h₀,pow_succ]
    by_cases h : i=0
    · simp [h]
    have hi : (-c)^i=(-c)*(-c)^(i-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    rw [Nat.add_sub_cancel,hi]
    push_cast
    constructor
    · ring
    simp; ring

theorem degenerate_nonzero (hc : 2 ≤ c) (hh : 2 ≤ H) (i : ℕ) :
    f (-2*c) c (i+1) ≠ 0 ∧ eval₂ (-2*c) c H i ≠ 0 := by
  have hn : -c ≠ 0 := by omega
  obtain ⟨j,hj|hj⟩ := Nat.even_or_odd' i
  · subst i
    obtain ⟨h₀,h₁,h₂,h₃⟩ := degenerate c j
    have h₄ : eval₂ (-2*c) c H (2*j) = (c+H+1+(H+1)*j)*(-c)^j := by
      unfold eval₂
      rw [h₀,h₁,h₂]
      by_cases h : j=0
      · simp [h]
      rw [show (-c)^j=(-c)*(-c)^(j-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
      ring
    rw [h₄,h₁]
    exact ⟨pow_ne_zero _ hn,mul_ne_zero (by positivity) (pow_ne_zero _ hn)⟩
  subst i
  obtain ⟨_,h₁,_,h₃⟩ := degenerate c j
  have h₂ := (degenerate c (j+1)).1
  rw [show 2*(j+1)=2*j+1+1 by omega] at h₂
  unfold eval₂
  rw [h₂,h₁,h₃,mul_zero,zero_mul,zero_sub]
  exact ⟨mul_ne_zero (by positivity) (pow_ne_zero _ hn), neg_ne_zero.mpr (mul_ne_zero (by positivity) (pow_ne_zero _ hn))⟩

private theorem f_bound (hc : 2≤c) (ht : |T+2*c|≤2*c) (i : ℕ) :
    |f T c i| ≤ (100*c)^i ∧ |f T c (i+1)| ≤ (100*c)^i := by
  induction i with
  | zero => simp [f]
  | succ i ih =>
    have h₀ : |coeff T c i| ≤ 2*c := by
      rcases pair T c i with h|h
      · rw [h.1,abs_one]; omega
      rw [h.1]; exact ht
    have h₁ := mul_le_mul h₀ ih.2 (abs_nonneg _) (by omega)
    have h₂ := mul_le_mul_of_nonneg_left ih.1 (show 0≤c by omega)
    rw [f,pow_succ]
    refine ⟨ih.2.trans (le_mul_of_one_le_right (by positivity) (by omega)),?_⟩
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by omega : 0≤c)]
    linarith only [h₁,h₂,mul_nonneg (by omega : 0≤c) (show 0≤(100*c)^i by positivity)]

private theorem eval_bound (hc : 2≤c) (hh : 2≤H) (hH : H≤c) (ht : |T+2*c|≤2*c) (i : ℕ) :
    |f T c (i+1)| ≤ (100*c)^(i+2) ∧ |eval₂ T c H i| ≤ (100*c)^(i+2) := by
  obtain ⟨h₁,h₂⟩ := f_bound hc ht i
  refine ⟨h₂.trans (pow_le_pow_right₀ (by omega) (by omega)),?_⟩
  have h₀ : |coeff T c i| ≤ 2*c := by
    rcases pair T c i with h|h
    · rw [h.1,abs_one]; omega
    rw [h.1]; exact ht
  unfold eval₂
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0≤c+H+1 by omega),
    abs_of_nonneg (by omega : 0≤c),abs_of_nonneg (by omega : 0≤H+1)]
  have h₃ := mul_le_mul
    (mul_le_mul (show c+H+1≤3*c by omega) h₀ (abs_nonneg _) (by omega)) h₂
    (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left (show H+1≤2*c by omega)
    (show 0≤c by omega)) h₁ (abs_nonneg _) (by positivity)
  rw [pow_add]
  nlinarith only [h₃,h₄,show 0≤c^2*(100*c)^i by positivity]

private theorem small_common_of {k : ℕ} {Q F M : ℤ} {i : ℕ}
    (hc : 2≤c) (hh : 2≤H) (hC : c=H*d)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hd : 0<d)
    (hp : (100*c)^(100*(i+1)) < P) (hQ : Q=c^i)
    (hF : F=f P c (i+1) ∨ F=B*coeff P c i*f P c (i+1)-c*(B-A)*f P c i)
    (hM : 0<M) (hsize : d*M*A*B^2≤(100*c)^k) (hk : k≤6+6*i)
    (hg : g∣F) (hg' : g∣M*B^2*coeff P c i*Q^2*(A*P+3*c*A-c*B)) :
    g^10 ≤ P := by
  let a := -2*c
  let b := H+1-2*c
  let n := d*M*A*B^2*Q^2
  have hH : H ≤ c := hC ▸ le_mul_of_one_le_right (by omega : 0≤H) (by omega : 1≤d)
  have ha : |a+2*c| ≤ 2*c := by unfold a; rw [abs_le]; omega
  have hb' : |b+2*c| ≤ 2*c := by unfold b; rw [abs_le]; omega
  have h₀ : A*P+3*c*A-c*B=A*(P-b) := by unfold b; rw [hB,hA]; ring
  have h₁ : g ∣ M*B^2*(P-a)*Q^2*(A*(P-b)) := by
    rw [h₀] at hg'
    have ht : coeff P c i ∣ P-a := by
      rcases pair P c i with h|h
      · rw [h.1]; exact one_dvd _
      rw [h.1,show P-a=P+2*c by unfold a;ring]
    exact hg'.trans (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul dvd_rfl ht) dvd_rfl) dvd_rfl)
  have h₂ : g ∣ n*(P-a)*(P-b) := by
    convert dvd_mul_of_dvd_left h₁ d using 1
    unfold n
    ring
  have h₄ : 0 < A := by rw [hA]; positivity
  have h₅ : 0 < B := by rw [hB]; positivity
  have h₆ : 0 < n := by unfold n; rw [hQ]; positivity
  have h₇ : n ≤ (100*c)^(k+2*i) := by
    unfold n
    rw [hQ,pow_add,pow_mul']
    exact mul_le_mul hsize (by gcongr;omega) (by positivity) (by positivity)
  have h₈ := eval_nonzero hC hh i
  have h₉ := degenerate_nonzero hc hh i
  have h₁₀ := eval_bound hc hh hH ha i
  have h₁₁ := eval_bound hc hh hH hb' i
  have hx : ∃ R S : ℤ, R≠0 ∧ S≠0 ∧ |R|≤(100*c)^(i+2) ∧ |S|≤(100*c)^(i+2) ∧ g∣n*R*S := by
    rcases hF with hF|hF
    · rw [hF] at hg
      exact ⟨_,_,h₉.1,h₈.1,h₁₀.1,h₁₁.1,eval_sub (fun T => f T c (i+1))
        (fun T h => f_mod h c _) a b hg h₂⟩
    have hg₀ : g∣d*eval₂ P c H i := by convert hg using 1; unfold eval₂; rw [hF,hB,hA];ring
    refine ⟨_,_,h₉.2,h₈.2,h₁₀.2,h₁₁.2,?_⟩
    -- Both evaluations use the same factor d.
    have hT (T : ℤ) : P ≡ T [ZMOD P-T] → eval₂ P c H i ≡ eval₂ T c H i [ZMOD P-T] :=
      fun h => eval_mod h c H i
    obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp (hT a (Int.modEq_sub ..))
    obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp (hT b (Int.modEq_sub ..))
    let X := eval₂ P c H i
    rw [show eval₂ a c H i=(P-a)*r+X by unfold X;omega,
      show eval₂ b c H i=(P-b)*s+X by unfold X;omega]
    have hy := dvd_add (dvd_mul_of_dvd_left h₂ (r*s))
      (dvd_mul_of_dvd_left hg₀ (M*A*B^2*Q^2*(X+(P-a)*r+(P-b)*s)))
    unfold n X
    convert hy using 1
    unfold X
    ring
  obtain ⟨R,S,hR,hS,hr,hs,hg⟩ := hx
  have hm := (Int.le_of_dvd (abs_pos.mpr (show n*R*S≠0 by positivity))
    (show |g|∣|n*R*S| by rwa [abs_dvd, dvd_abs]))
  rw [abs_mul,abs_mul,abs_of_nonneg h₆.le] at hm
  have hbound := hm.trans (mul_le_mul (mul_le_mul h₇ hr (abs_nonneg _) (by positivity))
    hs (abs_nonneg _) (by positivity))
  rw [←pow_add,←pow_add] at hbound
  have hlast := pow_le_pow_left₀ (abs_nonneg g) hbound 10
  rw [←pow_mul,show |g|^10=g^10 from (by rw [←abs_pow,abs_of_nonneg (by positivity)])] at hlast
  exact hlast.trans ((pow_le_pow_right₀ (by omega) (by omega)).trans hp.le)

theorem small_common {Q F M : ℤ} {i : ℕ}
    (hc : 2≤c) (hh : 2≤H) (hC : c=H*d)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hb : B≤4*c) (hd : 0<d) (hd' : d≤2)
    (hp : (100*c)^(100*(i+1)) < P) (hQ : Q=c^i)
    (hF : F=f P c (i+1) ∨ F=B*coeff P c i*f P c (i+1)-c*(B-A)*f P c i)
    (hM : 0<M) (hM' : M≤c) (hg : g∣F) (hg' : g∣M*B^2*coeff P c i*Q^2*(A*P+3*c*A-c*B)) :
    g^10 ≤ P := by
  have ha : 0 < A := by rw [hA]; positivity
  have hb₀ : 0 < B := by rw [hB]; positivity
  have h₇' : A ≤ 100*c := by nlinarith only [hA,hB,hb,hh,hd,hc]
  have h₈ : d*M*A*B^2 ≤ (100*c)^5 := by
    rw [show (100*c)^5=100*c*(100*c)*(100*c)*(100*c)^2 by ring]
    gcongr <;> omega
  exact small_common_of hc hh hC hA hB hd hp hQ hF hM h₈ (by omega) hg hg'

theorem common_wide {Q F M : ℤ} {i : ℕ}
    (hc : 2≤c) (hh : 2≤H) (hC : c=H*d)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hb : B≤4*c^2) (hd : 0<d) (hd' : d≤c) (hi : 1 ≤ i)
    (hp : (100*c)^(100*(i+1)) < P) (hQ : Q=c^i)
    (hF : F=f P c (i+1) ∨ F=B*coeff P c i*f P c (i+1)-c*(B-A)*f P c i)
    (hM : 0<M) (hM' : M≤c) (hg : g∣F) (hg' : g∣M*B^2*coeff P c i*Q^2*(A*P+3*c*A-c*B)) :
    g^10 ≤ P := by
  have ha : 0 < A := by rw [hA]; positivity
  have hb₀ : 0 < B := by rw [hB]; positivity
  have ha' : A ≤ (100*c)^2 := by rw [hA]; nlinarith
  have hb' : B ≤ (100*c)^2 := by nlinarith
  have h₈ : d*M*A*B^2 ≤ (100*c)^8 := by
    rw [show (100*c)^8=100*c*(100*c)*(100*c)^2*((100*c)^2)^2 by ring]
    gcongr <;> omega
  exact small_common_of hc hh hC hA hB hd hp hQ hF hM h₈ (by omega) hg hg'

theorem small_gcd {Q F : ℤ} {i : ℕ}
    (hc : 2≤c) (hh : 2≤H) (hC : c=H*d)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hb : B≤4*c) (hd : 0<d) (hd' : d≤2)
    (hp : (100*c)^(100*(i+1)) < P) (hQ : Q=c^i)
    (hF : F=f P c (i+1) ∨ F=B*coeff P c i*f P c (i+1)-c*(B-A)*f P c i)
    (hg : g∣F) (hg' : g∣B^2*coeff P c i*Q^2*(A*P+3*c*A-c*B)) :
    g^10 ≤ P :=
  small_common hc hh hC hA hB hb hd hd' hp hQ hF (by decide : (0:ℤ)<1) (by omega) hg
    (by simpa using hg')

end A211384BoxPell
