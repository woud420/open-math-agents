import A211384ABCPellQuadratic

/-!
# A Belyi map for all depressed cubics with three distinct roots

For F=T³−3QT set Y=F², a=|R²−4Q³|, b=min(R²,4Q³).
Since a+b=max(R²,4Q³), the difference
  ((Y−a−b)^a Y^b)² − (a^a b^b)²
is divisible by (Y−b)². The factorization
  Y−4Q³=(T²−Q)²(T²−4Q)
saves an additional factor T²−Q in the radical.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
set_option maxHeartbeats 2400000

private theorem cubic_dvd {A B C D F U V W X Y Z a b g : ℕ}
    (ha : 1≤a) (hb : 1≤b)
    (hX : X*Z=D*V*W*(U^2*Y)) (hB : B=Z^2*g)
    (hC : C=(X^a*(F^2)^b)^2) :
    A*B*C ∣ (A*D*V*(W*U*Y*F*g))^(2*(4*(a+b))) := by
  let k := 4*(a+b)
  have hk : 0<k := by unfold k;omega
  have hz : 2≤k := by unfold k;omega
  have hx : a*2≤k := by unfold k;omega
  have hf : (2*b)*2≤k := by unfold k;omega
  have h₀ : X^(a*2)*Z^2 ∣ (D*V*W*U^2*Y)^k := by
    rw [show D*V*W*U^2*Y=X*Z by rw [hX];ring,mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hx) (pow_dvd_pow _ hz)
  have h₁ : D*V*W*U^2*Y ∣ (D*V*W*U*Y)^2 := by
    rw [show D*V*W*U^2*Y=D*V*W*Y*U^2 by ring,
        show D*V*W*U*Y=D*V*W*Y*U by ring,mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) dvd_rfl
  have h₂ := h₀.trans (pow_dvd_pow_of_dvd h₁ k)
  rw [←pow_mul] at h₂
  have h₃ : A*F^(2*b*2)*g ∣ (A*F*g)^(2*k) := by
    rw [mul_pow,mul_pow]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (pow_dvd_pow _ (by omega)))
      (dvd_pow_self _ (by omega))
  have h₄ := Nat.mul_dvd_mul h₂ h₃
  rw [←mul_pow] at h₄
  rw [hB,hC]
  convert h₄ using 1 <;> ring

private theorem margin {T K Z U Y F W g : ℕ}
    (ht : 2*K≤T)
    (hu : U≤T^2) (hy : Y ≤ T^2)
    (hf : F≤T^3) (hw : W≤2*T^3)
    (hz : 3*T^6 ≤ 4*Z) :
    W*U*Y*F*g*K^2 ≤ Z^2*g := by
  have h₀ : W*U*Y*F ≤ 2*T^3*T^2*T^2*T^3 := by gcongr
  have h₁ := Nat.mul_le_mul h₀ (Nat.pow_le_pow_left ht 2)
  have h₂ := Nat.pow_le_pow_left hz 2
  have h₃ : W*U*Y*F*K^2 ≤ Z^2 := by
    nlinarith only [h₁,h₂,Nat.zero_le (T^12)]
  rw [mul_right_comm _ g]
  exact Nat.mul_le_mul_right g h₃

private def depCost (H D a b : ℕ) := (a^a*b^b)^2*D*H^(12*(a+b))

private theorem transform {H K T D V F U W Y Z X a b : ℕ}
    (hh : 2≤H) (hd : 0<D) (ht : 2*K≤T) (ht' : T≤H*K)
    (ha : 1≤a) (hb : 1≤b) (hx : a<X) (hb' : b<F^2)
    (hX : X*Z=D*V*W*(U^2*Y))
    (hZ : X+a=Z) (hF : Z+b=F^2)
    (hu : U≤T^2) (hy : Y≤T^2) (hf : F≤T^3) (hw : W≤2*T^3)
    (hz : 3*T^6≤4*Z) (hl : K^6 ≤ X) (hw' : 0<W) (hu' : 0<U) (hy' : 0<Y) :
    let M := depCost H D a b
    let n := 12*(a+b)
    ∃ A B C N k : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ (M*V*N)^k ∧
      0<M ∧ 0<N ∧ 3≤n ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C := by
  intro M n
  let A := (a^a*b^b)^2
  let C := (X^a*(F^2)^b)^2
  let B := C-A
  have hA : 0<A := by unfold A; positivity
  have hF₀ : 0<F := by
    by_contra! h
    simp [show F=0 by omega] at hb'
  have hAC : A<C :=
    Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_lt_of_le
      (Nat.pow_lt_pow_left hx (by omega : a ≠ 0))
      (Nat.pow_le_pow_left hb'.le b) (pow_pos (by positivity : 0<F^2) b)) (by decide)
  have hB : 0<B := Nat.sub_pos_of_lt hAC
  have hsum : A+B=C := Nat.add_sub_of_le hAC.le
  have hM : M=A*D*H^n := rfl
  have hM₀ : 0<M := by rw [hM]; positivity
  have hZ' : Z^2∣B := by
    have h := A211384BoxCubic.d2_mod ha hb hZ
    rw [hF] at h
    exact h
  obtain ⟨g,hg⟩ := hZ'
  have hg₀ : 0<g := Nat.pos_of_mul_pos_left (show 0<Z^2*g by omega)
  let N := W*U*Y*F*g
  have hN : 0<N := by unfold N; positivity
  let k := 2*(4*(a+b))
  have h₁ : A*D ≤ M := hM.symm ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have h₂ : A ≤ M := (Nat.le_mul_of_pos_right _ hd).trans h₁
  refine ⟨A,B,C,N,k,hA,hB,hsum,(Nat.le_of_dvd hA (Nat.gcd_dvd_left ..)).trans h₂,
    ?_,hM₀,hN,by unfold n;omega,?_,?_,?_⟩
  · have h := cubic_dvd (A:=A) ha hb hX hg (show C=(X^a*(F^2)^b)^2 by rfl)
    exact h.trans (pow_dvd_pow_of_dvd (mul_dvd_mul (mul_dvd_mul
      (show A*D∣M by rw [hM];exact dvd_mul_right ..) dvd_rfl) dvd_rfl) _)
  · have h₃ : F^2 ≤ (H*K)^6 := by
      rw [show 6=3*2 by decide,pow_mul]
      exact Nat.pow_le_pow_left (hf.trans (Nat.pow_le_pow_left ht' 3)) _
    have h₄ : X ≤ (H*K)^6 := (by omega : X≤F^2).trans h₃
    have h₅ : C ≤ (H*K)^n := by
      unfold C n
      apply (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left h₄ a)
        (Nat.pow_le_pow_left h₃ b)) 2).trans
      rw [←pow_add,←pow_mul,←pow_mul,show 6*((a+b)*2)=12*(a+b) by omega]
    rw [mul_pow] at h₅
    exact h₅.trans (Nat.mul_le_mul_right _ (by rw [hM];exact Nat.le_mul_of_pos_left _ (by positivity)))
  · have h₃ : K^6 ≤ F^2 := by omega
    unfold C n
    rw [show 12*(a+b)=6*(a+b)*2 by omega,pow_mul,pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hl a)
      (Nat.pow_le_pow_left h₃ b)) 2
  exact (margin (g:=g) ht hu hy hf hw hz).trans (hg.symm.le.trans (by omega))

private theorem deliver {H K T D V Q R : ℕ}
    (hh : 2≤H) (hd : 0<D) (ht : 2*K≤T) (ht' : T≤H*K)
    (hq : 0<Q) (hr : 0<R) (hne : R^2≠4*Q^3) (hk₁ : 30*Q≤K) (hk₂ : 3*R≤K)
    (he : D*V+3*Q*T+R=T^3 ∨ D*V+3*Q*T=T^3+R) :
    let b := min (R^2) (4*Q^3)
    let a := max (R^2) (4*Q^3)-b
    let M := depCost H D a b
    let n := 12*(a+b)
    ∃ A B C N k : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ (M*V*N)^k ∧
      0<M ∧ 0<N ∧ 3≤n ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C := by
  intro b a M n
  let d := max (R^2) (4*Q^3)
  let F := T^3-3*Q*T
  let U := T^2-Q
  let Y := T^2-4*Q
  let X := F^2-d
  let Z := F^2-b
  have ht₀ : 0<T := by omega
  have ha : 1≤a := by unfold a b;omega
  have hb : 1≤b := by unfold b; exact le_min (Nat.one_le_pow 2 R hr) (show 0<4*Q^3 by positivity)
  have hb₀ : b<d := by unfold b d;omega
  have hd₁ : d=a+b := (Nat.sub_add_cancel hb₀.le).symm
  have h₁ : 30*Q<T^2 := by nlinarith
  have h₂ : 3*Q*T≤T^3 := by nlinarith only [Nat.mul_le_mul_right T h₁.le,Nat.zero_le (Q*T)]
  have hF : F+3*Q*T=T^3 := Nat.sub_add_cancel h₂
  have hU : U+Q=T^2 := Nat.sub_add_cancel (by omega)
  have hY : Y+4*Q=T^2 := Nat.sub_add_cancel (by omega)
  have h₃ : 15*T^3 ≤ 16*F := by
    have h₄ : 48*Q ≤ T^2 := by nlinarith
    nlinarith only [hF,Nat.mul_le_mul_right T h₄]
  have h₄ : 16*d ≤ T^6 := by
    have hd₀ : d=R^2 ∨ d=4*Q^3 := by unfold d;omega
    rcases hd₀ with h|h
    · rw [h]
      have h₅ := Nat.pow_le_pow_left (show 4*R ≤ T by omega) 2
      rw [mul_pow] at h₅
      exact h₅.trans (Nat.pow_le_pow_right ht₀ (by decide))
    rw [h]
    have h₅ := Nat.pow_le_pow_left (show 4*Q ≤ T^2 by omega) 3
    nlinarith only [h₅]
  have h₅ := Nat.pow_le_pow_left h₃ 2
  have h₆ : 3*T^6+4*d≤4*F^2 := by nlinarith only [h₄,h₅,Nat.zero_le (T^6)]
  have h₇ : 0<T^6 := by positivity
  have hX : X+d=F^2 := Nat.sub_add_cancel (by omega)
  have hZ : Z+b=F^2 := Nat.sub_add_cancel (by omega)
  have hz : 3*T^6 ≤ 4*Z := by omega
  have hl : K^6≤X := by nlinarith only [h₆,hX,Nat.pow_le_pow_left ht 6]
  have h₈ : F^2=U^2*Y+4*Q^3 := by
    have he₁ : (F:ℤ)+3*Q*T=T^3 := by exact_mod_cast hF
    have he₂ : (U:ℤ)+Q=T^2 := by exact_mod_cast hU
    have he₃ : (Y:ℤ)+4*Q=T^2 := by exact_mod_cast hY
    suffices h : (F:ℤ)^2=U^2*Y+4*Q^3 by exact_mod_cast h
    rw [show (F:ℤ)=T^3-3*Q*T by omega,show (U:ℤ)=T^2-Q by omega,show (Y:ℤ)=T^2-4*Q by omega]
    ring
  obtain ⟨W,hw,hw',he'⟩ : ∃ W : ℕ, W≤2*T^3 ∧ 0<W ∧ F^2=D*V*W+R^2 := by
    have ht₁ : R<F := by nlinarith only [h₃,Nat.le_self_pow (by decide : 3≠0) T,hk₂,ht,hr]
    rcases he with h|h
    · refine ⟨F+R,by omega,by omega,?_⟩
      have h₉ : D*V+R=F := by omega
      rw [←h₉]
      ring
    refine ⟨F-R,by omega,by omega,?_⟩
    have h₉ : F+R=D*V := by omega
    rw [←h₉]
    nlinarith only [congrArg (fun t => (F+R)*t) (Nat.sub_add_cancel ht₁.le)]
  have hm : X*Z=D*V*W*(U^2*Y) := by
    rcases le_total (R^2) (4*Q^3) with h|h
    · unfold d at hX
      unfold b at hZ
      rw [max_eq_right h] at hX
      rw [min_eq_left h] at hZ
      rw [show X=U^2*Y by omega,show Z=D*V*W by omega,mul_comm]
    unfold d at hX
    unfold b at hZ
    rw [max_eq_left h] at hX
    rw [min_eq_right h] at hZ
    rw [show X=D*V*W by omega,show Z=U^2*Y by omega]
  exact transform hh hd ht ht' ha hb (by omega) (by omega) hm (by omega) hZ
    (by omega) (by omega) (by omega) hw hz hl hw' (by omega) (by omega)

theorem depressed_eventual {H Q R D : ℕ} (hh : 2≤H) (hq : 0<Q)
    (hr : 0<R) (hd : 0<D) (hne : R^2≠4*Q^3) :
    ∀ᶠ K : ℕ in atTop, ∀ V T : ℕ, 0<V → V≤2*H*K^3 → 2*K≤T → T≤H*K →
      (D*V+3*Q*T+R=T^3 ∨ D*V+3*Q*T=T^3+R) → K^7 < mass V 1 1 ^ 8 := by
  let b := min (R^2) (4*Q^3)
  let a := max (R^2) (4*Q^3)-b
  let Z := H+(a+b)
  let M := depCost Z D a b
  have hh₀ : H ≤ Z := Nat.le_add_right ..
  have hz : 2 ≤ Z := hh.trans hh₀
  have hn : 12*(a+b) ≤ 32*Z^2 := by
    have h := Nat.le_self_pow (by decide : 2≠0) Z
    have h₀ : a+b ≤ Z := Nat.le_add_left ..
    omega
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (30*Q),
    eventually_ge_atTop (3*R),eventually_ge_atTop (M^128),eventually_ge_atTop (Z^128),
    ht.eventually (eventually_ge_atTop (heightThreshold (1/(1024*Z^2)) : ℝ))]
    with K hk hq₀ hr₀ hm₀ hz₀ ht' V T hv hv₁ hu hu₁ he
  obtain ⟨A,B,C,N,k,hA,hB,hsum,hg,hf,hm,hN,h₁,h₂,h₃,h₄⟩ :=
    deliver hz hd hu (hu₁.trans (Nat.mul_le_mul_right _ hh₀)) hq hr hne hq₀ hr₀ he
  have hv₂ : V ≤ 2*Z*K^3 := hv₁.trans (by gcongr)
  exact plus_explicit hk hz hv₂ hv hA hB hsum hg hf hm hN h₁ hn h₂ h₃ h₄ hm₀ hz₀ ht'

end A211384ABC

#print axioms A211384ABC.depressed_eventual
