import A211384BoxDepressed

/-!
# A cubic with a positive linear coefficient

For F = T³ + 3QT, write b = R², a = b + 4Q³ and Z = F² − b.
The difference bᵇ(Z+a)ᵃ − aᵃ(Z+b)ᵇ vanishes twice at Z = 0.
Also Z+a = (T²+Q)²(T²+4Q). Removing these two repeated factors
leaves enough room in the radical for an application of effective abc.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter

set_option maxHeartbeats 1800000

private theorem expansion (z x m : ℕ) :
    (z+x)^(m+1) ≡ x^(m+1)+(m+1)*x^m*z [MOD z^2] := by
  induction m with
  | zero => simp [add_comm]; rfl
  | succ m ih =>
    rw [pow_succ (z+x) (m+1)]
    apply (ih.mul_right (z+x)).trans
    rw [show (x^(m+1)+(m+1)*x^m*z)*(z+x) =
        (x^(m+1+1)+(m+1+1)*x^(m+1)*z)+(m+1)*x^m*z^2 by ring]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
      (by rw [Nat.add_sub_cancel_left];exact dvd_mul_left ..) |>.symm

private theorem at_diagonal (z : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (z+a)^a ≡ a^a*(1+z) [MOD z^2] := by
  have h := expansion z a (a-1)
  rw [Nat.sub_add_cancel ha,←pow_succ',Nat.sub_add_cancel ha,←mul_one_add] at h
  exact h

private theorem plus_mod {z a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    z^2 ∣ b^b*(z+a)^a-a^a*(z+b)^b := by
  apply Nat.ModEq.dvd'
  apply ((at_diagonal z hb).mul_left (a^a)).trans
  rw [←mul_assoc,mul_comm (a^a),mul_assoc]
  exact ((at_diagonal z ha).mul_left (b^b)).symm

private theorem plus_gcd {x a b t : ℕ} (h : b ≤ a) :
    (a^a*x^b).gcd (b^b*(x+t)^a) ∣ a^a*b^b*t^a := by
  let g := (a^a*x^b).gcd (b^b*(x+t)^a)
  have h₁ : g ∣ a^a*b^b*x^a := by
    rw [mul_right_comm]
    exact (Nat.gcd_dvd_left ..).trans ((Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h)).trans
      (dvd_mul_right ..))
  have h₂ : g ∣ a^a*b^b*(x+t)^a := by
    rw [mul_assoc]
    exact (Nat.gcd_dvd_right ..).trans (dvd_mul_left ..)
  have hg := Nat.dvd_gcd h₁ h₂
  rw [Nat.gcd_mul_left,Nat.pow_gcd_pow,add_comm x t,Nat.gcd_add_self_right] at hg
  exact hg.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right ..) _))

private theorem support_plus {a b D V W F Z U Y g : ℕ}
    (h : b ≤ a) (ha : 1 ≤ a)
    (hZ : Z=D*V*W) (hX : Z+a=U^2*Y) :
    a^a*(F^2)^b * (Z^2*g) * (b^b*(Z+a)^a) ∣
      (a^a*b^b*D*V*(W*U*Y*F*g))^(2*a) := by
  rw [hX,hZ,show a^a*(F^2)^b*((D*V*W)^2*g)*(b^b*(U^2*Y)^a) =
      a^a*b^b*(D*V*W)^2*U^(2*a)*Y^a*F^(2*b)*g by
    rw [mul_pow (U^2),←pow_mul,←pow_mul];ring]
  rw [show a^a*b^b*D*V*(W*U*Y*F*g) = a^a*b^b*(D*V*W)*U*Y*F*g by ring]
  set M := a^a*b^b
  set J := D*V*W
  simp only [mul_pow]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (pow_dvd_pow _ (by omega))) dvd_rfl)
    (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))) (dvd_pow_self _ (by omega))

private theorem margin_plus {T K Z U Y F W g : ℕ}
    (ht : 32*K≤T)
    (hu : U≤2*T^2) (hy : Y≤2*T^2)
    (hf : F≤2*T^3) (hw : W≤3*T^3)
    (hz : T^6 ≤ 2*Z) :
    W*U*Y*F*g*K^2 ≤ Z^2*g := by
  have h₀ : W*U*Y*F ≤ (3*T^3)*(2*T^2)*(2*T^2)*(2*T^3) := by gcongr
  have h₁ := Nat.mul_le_mul h₀ (Nat.pow_le_pow_left ht 2)
  have h₂ := Nat.pow_le_pow_left hz 2
  have h₃ : W*U*Y*F*K^2 ≤ Z^2 := by
    nlinarith only [h₁,h₂,Nat.zero_le (T^12)]
  rw [mul_right_comm _ g]
  exact Nat.mul_le_mul_right g h₃

private theorem rise {K X a b z : ℕ} (hk : a^a < K) (hb : 0 < b) (ha : b<a)
    (hX : K^6≤X) (hz : z≤X) :
    a^a*z^b < b^b*X^a := by
  have hk' : 0<K := by omega
  have h₁ : a^a<X := hk.trans_le ((Nat.le_self_pow (by decide : 6≠0) K).trans hX)
  have h₂ : 0<X := by omega
  calc
    a^a*z^b < X*X^b :=
      Nat.mul_lt_mul_of_lt_of_le h₁ (Nat.pow_le_pow_left hz b) (pow_pos h₂ b)
    _ ≤ X^a := by rw [←pow_succ']; exact Nat.pow_le_pow_right h₂ ha
    _ ≤ b^b*X^a := Nat.le_mul_of_pos_left _ (pow_pos hb b)

theorem depressed_positive {H Q R D : ℕ} (hh : 2≤H) (hq : 0<Q)
    (hr : 0<R) (hd : 0<D) :
    ∀ᶠ K : ℕ in atTop, ∀ V T : ℕ, 0<V → V≤2*H*K^3 → 32*K≤T → T≤H*K →
      D*V+R=T^3+3*Q*T → K^7 < mass V 1 1 ^ 8 := by
  let b := R^2
  let t := 4*Q^3
  let a := b+t
  let n := 6*a
  let M := a^a*b^b*D*t^a*(8*H^6)^a
  let J := H+a
  have hb : 0<b := by unfold b;positivity
  have ht : 0<t := by unfold t;positivity
  have ha : b<a := Nat.lt_add_of_pos_right ht
  have ha₀ : 0<a := by omega
  have hm : 0<M := by unfold M;positivity
  have hJ : H≤J := Nat.le_add_right ..
  have hJ' := hh.trans hJ
  have hn : n≤32*J^2 := by
    have := Nat.le_self_pow (by decide : 2≠0) J
    have : a≤J := Nat.le_add_left ..
    unfold n
    omega
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (4*Q),eventually_ge_atTop R,
    eventually_gt_atTop (a^a),eventually_ge_atTop (M^128),eventually_ge_atTop (J^128),
    hlog.eventually (eventually_ge_atTop (heightThreshold (1/(1024*J^2)) : ℝ))]
    with K hk hq₀ hr₀ ha' hm' hJ₁ hlog' V T hv hv₁ hu hu' he
  let F := T^3+3*Q*T
  let W := F+R
  let U := T^2+Q
  let Y := T^2+4*Q
  let Z := D*V*W
  let X := Z+a
  let A := a^a*(F^2)^b
  let C := b^b*X^a
  let B := C-A
  have h₀ : 0<T := by omega
  have h₁ : 4*Q ≤ T^2 := (by omega : 4*Q≤T).trans (Nat.le_self_pow (by decide) T)
  have h₂ : 2*R ≤ T^3 := (by omega : 2*R≤T).trans (Nat.le_self_pow (by decide) T)
  have hF : F≤2*T^3 := by
    unfold F
    nlinarith only [Nat.mul_le_mul_right T h₁,Nat.zero_le (Q*T)]
  have hF' : T^3 ≤ F := Nat.le_add_right ..
  have hw : W≤3*T^3 := by unfold W;omega
  have hu₀ : U≤2*T^2 := by unfold U;omega
  have hy : Y≤2*T^2 := by unfold Y;omega
  have h₃ : Z+b=F^2 := by
    unfold Z W b
    rw [show F=D*V+R from he.symm]
    ring
  have h₄ : X=F^2+t := by unfold X a;omega
  have h₅ : X=U^2*Y := by rw [h₄];unfold F t U Y;ring
  have hx : K^6≤X := by
    have h₆ : K^3≤F := (Nat.pow_le_pow_left (by omega : K≤T) 3).trans hF'
    have h₇ := Nat.pow_le_pow_left h₆ 2
    rw [←pow_mul] at h₇
    exact h₇.trans (by omega)
  have hZ : T^6≤2*Z := by
    have h₆ := Nat.pow_le_pow_left hF' 2
    have h₇ := Nat.pow_le_pow_left h₂ 2
    unfold b at h₃
    nlinarith only [h₆,h₇,h₃,Nat.zero_le (R^2)]
  have hA : 0<A := by unfold A F;positivity
  have hC : A<C := rise ha' hb ha hx (by omega)
  have hB : 0<B := Nat.sub_pos_of_lt hC
  have hsum : A+B=C := Nat.add_sub_of_le hC.le
  have hgcd : A.gcd B ≤ M := by
    have h₆ := plus_gcd (x:=F^2) (t:=t) ha.le
    rw [←h₄] at h₆
    have h₇ : A.gcd B ∣ a^a*b^b*t^a := by
      apply dvd_trans _ h₆
      change A.gcd B ∣ A.gcd C
      rw [←hsum,add_comm A B,Nat.gcd_add_self_right]
    exact Nat.le_of_dvd hm (h₇.trans (by
      unfold M
      rw [mul_right_comm _ D]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _))
  obtain ⟨g,hg⟩ : Z^2∣B := by
    have h := plus_mod (z:=Z) ha₀ hb
    rw [h₃] at h
    exact h
  have hg₀ : 0<g := Nat.pos_of_mul_pos_left (show 0<Z^2*g by omega)
  let N := W*U*Y*F*g
  have hN : 0<N := by unfold N U Y W F;positivity
  have hdiv : A*B*C ∣ (M*V*N)^(2*a) := by
    rw [hg]
    exact (support_plus (F:=F) (g:=g) ha.le ha₀ (show Z=D*V*W by rfl) h₅).trans
      (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul (Nat.mul_dvd_mul (show a^a*b^b*D∣M by
        unfold M;exact dvd_mul_of_dvd_left (dvd_mul_right ..) _) dvd_rfl) dvd_rfl) _)
  have hupper : C ≤ M*K^n := by
    have h₆ : X ≤ (2*T^2)^2*(2*T^2) := by rw [h₅];gcongr
    have h₇ : X ≤ 8*H^6*K^6 := h₆.trans (by
      rw [show (2*T^2)^2*(2*T^2)=8*T^6 by ring,mul_assoc,←mul_pow]
      gcongr)
    have h₈ : b^b*(8*H^6)^a ≤ M := by
      unfold M
      apply Nat.mul_le_mul_right
      exact (Nat.le_mul_of_pos_left _ (pow_pos ha₀ a)).trans
        ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ (pow_pos ht a)))
    unfold C n
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₇ a)).trans
    rw [mul_pow (8*H^6),←mul_assoc,←pow_mul K]
    exact Nat.mul_le_mul_right _ h₈
  have hlower : K^n ≤ C := by
    unfold C n
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hx a).trans (Nat.le_mul_of_pos_left _ (pow_pos hb b))
  have hmargin : N*K^2 ≤ C :=
    (margin_plus (g:=g) hu hu₀ hy hF hw hZ).trans (hg.symm.le.trans (by omega))
  exact plus_explicit hk hJ' (hv₁.trans (by gcongr)) hv hA hB hsum hgcd hdiv hm hN
    (by unfold n;omega) hn hupper hlower hmargin hm' hJ₁ hlog'

end A211384ABC

#print axioms A211384ABC.depressed_positive
