import A211384BridgeCubic
import A211384ABCPellDivForm

/-!
# Excluding a common factor between the quadratic and linear forms

A zero resultant forces t to have rational slope in H with small
coefficients. Substituting this slope into the equation for X violates
the forbidden neighborhood of a rational multiple of H³.
-/

namespace A211384ABC.DivGap
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 110000000

variable {N H X Y s R D t u v g : ℕ} {j : ℤ}

private theorem near {K W U r k T x y : ℤ}
    (hk : 100≤K) (hw : 1≤W) (hs : 0<k) (hs' : k≤K)
    (ht : |T|≤K*W) (her : |r*U-k*W*T^2|≤K^12*W^2)
    (hy : 0<y) (hy' : y≤K^32) (hx : 0<x) (hx' : x≤K^32)
    (he : |y*T-x*W|≤2*K^32) :
    |2*(y^2*r)*U-(2*k*x^2)*W^3|≤K^100*W^2 := by
  have hk₀ : 0<K := by omega
  have hw₁ : 0<W := by omega
  have h₂ : |y*T+x*W| ≤ K^34*W := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos hy,abs_of_pos (by positivity : 0<x*W)]
    calc
      _ ≤ K^32*(K*W)+K^32*W := by gcongr
      _ = K^32*(K+1)*W := by ring
      _ ≤ K^34*W := by rw [show K^34=K^32*K^2 by ring];gcongr;nlinarith
  have h₃ : |2*k*W*((y*T-x*W)*(y*T+x*W))| ≤ K^68*W^2 := by
    rw [abs_mul,abs_mul (y*T-x*W),abs_of_pos (by positivity : 0<2*k*W)]
    calc
      _ ≤ 2*K*W*(2*K^32*(K^34*W)) := by gcongr
      _ = 4*K^67*W^2 := by ring
      _ ≤ _ := by rw [pow_succ' K 67];gcongr;omega
  have h₄ : |2*y^2*(r*U-k*W*T^2)| ≤ K^77*W^2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*y^2)]
    calc
      _ ≤ K*(K^32)^2*(K^12*W^2) := by gcongr;omega
      _ = _ := by ring
  rw [show 2*(y^2*r)*U-(2*k*x^2)*W^3 =
    2*k*W*((y*T-x*W)*(y*T+x*W))+2*y^2*(r*U-k*W*T^2) by ring]
  apply (abs_add_le ..).trans
  apply (add_le_add h₃ h₄).trans
  have h₅ : K^68 ≤ K^77 := pow_le_pow_right₀ (by omega) (by decide)
  have h₆ : 2 ≤ K^23 := (show 2≤K by omega).trans (le_self_pow₀ (by omega) (by decide))
  rw [←add_mul,show K^100=K^23*K^77 by ring]
  exact mul_le_mul_of_nonneg_right (le_trans (by omega : K^68+K^77≤2*K^77)
    (mul_le_mul_of_nonneg_right h₆ (by positivity))) (sq_nonneg _)

private theorem error {K W U r k T ε δ : ℤ}
    (hk : 100≤K) (hw : 1≤W) (hr : 0<r) (hr' : r≤K^8)
    (hs : 0<k) (hs' : k≤K) (ht : |T|≤K*W)
    (hε : |ε|≤K) (hδ : |δ|≤K*(W+1))
    (her : (U+T+ε)*r+k*T*δ=k*W*T^2) : |r*U-k*W*T^2|≤K^12*W^2 := by
  have hw₀ : 0<W := by omega
  have hk₀ : 0<K := by omega
  rw [←her,show r*U-((U+T+ε)*r+k*T*δ)= -((T+ε)*r+k*T*δ) by ring,abs_neg]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul (k*T),abs_mul k,abs_of_pos hr,abs_of_pos hs]
  have h₁ : |T+ε| ≤ 2*K*W := by
    apply (abs_add_le ..).trans
    nlinarith only [ht,hε,mul_le_mul_of_nonneg_left hw hk₀.le]
  have h₂ : |δ| ≤ K*(2*W) := hδ.trans (by gcongr;omega)
  calc
    _ ≤ 2*K*W*K^8+K*(K*W)*(K*(2*W)) := by gcongr
    _ ≤ 2*K*W^2*K^8+K^7*(K*W)*(K*(2*W)) := by
      have : W≤W^2 := by nlinarith
      gcongr
      exact le_self_pow₀ (by omega) (by decide)
    _ = 4*K^9*W^2 := by ring
    _ ≤ K^10*W^2 := by rw [pow_succ' K 9];gcongr;omega
    _ ≤ _ := by gcongr;omega

private theorem straight {a b c d z W T P U V r : ℤ}
    (he : z*(a*U^2-b*U*V-c*V^2) = r*(-d*U-P*V))
    (ht : T=z*U) (hv : r*(W+1)=z*V)
    (hr : a*P^2+b*P*d-c*d^2=0) :
    d*T= r*(-P*(W+1)-0) ∨ a*d*T=r*((a*P+b*d)*(W+1)-d^2) := by
  have h : (d*U+P*V)*(a*d*T-r*((a*P+b*d)*(W+1)-d^2))=0 := by
    rw [ht,mul_sub r,mul_left_comm r, hv]
    linear_combination d^2*he - z*V^2*hr
  rcases mul_eq_zero.mp h with h|h
  · left
    rw [ht,sub_zero,mul_left_comm r,hv]
    linear_combination z*h
  right
  exact sub_eq_zero.mp h
private theorem sizes {a b d P K : ℤ} (hk : 100≤K)
    (ha : 0<a) (ha' : a≤K^3)
    (hb' : b≤K^10)
    (hd : 0<d) (hd' : d≤K^10)
    (hp : |P|≤K^13) :
    d≤K^32 ∧ -P≤K^32 ∧ a*d≤K^32 ∧ a*P+b*d≤K^32 ∧ d^2≤K^32 := by
  have hk₀ : 1≤K := by omega
  have h₀ := pow_le_pow_right₀ hk₀ (by decide : 13≤32)
  refine ⟨hd'.trans (pow_le_pow_right₀ hk₀ (by decide)),by rw [abs_le] at hp;omega,
    (mul_le_mul ha' hd' hd.le (by positivity)).trans (by rw [←pow_add];exact h₀),?_,
    (pow_le_pow_left₀ hd.le hd' 2).trans (by rw [←pow_mul];exact pow_le_pow_right₀ hk₀ (by decide))⟩
  have hp₁ := (le_abs_self P).trans hp
  calc
    _ ≤ a*K^13+b*d := by gcongr
    _ ≤ K^3*K^13+K^10*K^10 := by gcongr
    _ = K^16+K^20 := by ring
    _ ≤ 2*K^20 := by linarith only [pow_le_pow_right₀ hk₀ (by decide : 16≤20)]
    _ ≤ K^21 := by rw [pow_succ' K 20];gcongr;omega
    _ ≤ _ := pow_le_pow_right₀ hk₀ (by decide)

private theorem eliminate {x y T : ℤ} (hn : 100≤N) (hn' : N^10000≤H)
    (hav : A211384Bridge.Avoid X H) (hs : 0<s) (hs' : s≤N) (hr : 0<R) (hr' : R≤N^8)
    (ht : |T|≤(N:ℤ)*H)
    (her : |(R:ℤ)*X-s*H*T^2|≤(N:ℤ)^12*(H:ℤ)^2)
    (hy : 0<y) (hy' : y≤(N:ℤ)^32) (h₁ : 0<x) (hx' : x≤(N:ℤ)^32)
    (he : |y*T-x*H|≤2*(N:ℤ)^32) : False := by
  have hn₀ : 0<N := by omega
  have h₀ : 0<H := (pow_pos hn₀ _).trans_le hn'
  have h := near (K:=N) (by omega) (by omega) (by omega) (by exact_mod_cast hs')
    ht her hy hy' h₁ hx' he
  have h₂ : 2*(s:ℤ)*x^2 ≤ (N:ℤ)^100 := calc
    _ ≤ (N:ℤ)*N*((N:ℤ)^32)^2 := by gcongr;omega
    _ = (N:ℤ)^66 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  have h₃ : y^2*(R:ℤ)≤(N:ℤ)^100 := calc
    _ ≤ ((N:ℤ)^32)^2*(N:ℤ)^8 := by gcongr;exact_mod_cast hr'
    _ = (N:ℤ)^72 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  lift x to ℕ using h₁.le
  lift y to ℕ using hy.le
  have hx₀ : 0<x := by omega
  have hy₀ : 0<y := by omega
  have h₄ := hav (2*s*x^2) (y^2*R) (N^100) (by positivity) (by positivity) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃) (by rw [←pow_mul];exact (Nat.pow_le_pow_right hn₀ (by decide)).trans hn')
  rw [abs_le] at h
  rcases h₄ with h₄|h₄
  · have h₅ : 2*((y:ℤ)^2*R)*X+(N:ℤ)^100*(H:ℤ)^2<2*(s:ℤ)*x^2*(H:ℤ)^3 := by
      exact_mod_cast h₄
    omega
  have h₅ : 2*(s:ℤ)*x^2*(H:ℤ)^3+(N:ℤ)^100*(H:ℤ)^2<2*((y:ℤ)^2*R)*X := by
    exact_mod_cast h₄
  omega


private theorem slope {N s R D : ℕ} {j T U W z V r : ℤ}
    (hn : 100≤N)
    (hd : 0<D) (hd' : D≤N) (hs : 0<s) (hs' : s≤N) (hr : 0<R) (hr' : R≤N^8)
    (hj : j.natAbs≤N^12)
    (hu : T=z*U) (hv : r*(W+1)=z*V)
    (he : z*(2*D*s*U^2-2*D*(s+R)*U*V-j*V^2)=r*(-(2*D*R*U)-(D*R+2*j)*V))
    (h : 2*D*s*(D*R+2*j)^2+2*D*(s+R)*(D*R+2*j)*(2*D*R)-j*(2*D*R)^2=0) :
    ∃ x y w : ℤ, 0<y ∧ y≤(N:ℤ)^32 ∧ 0<x ∧ x≤(N:ℤ)^32 ∧
      0≤w ∧ w≤(N:ℤ)^32 ∧ y*T=r*(x*(W+1)-w) := by
  let a := 2*(D:ℤ)*s
  let b := 2*(D:ℤ)*(s+R)
  let d := 2*(D:ℤ)*R
  let P := (D:ℤ)*R+2*j
  have hk₀ : 100≤(N:ℤ) := by omega
  have hk₁ : (R:ℤ)≤(N:ℤ)^8 := by exact_mod_cast hr'
  have hk₂ : (s:ℤ)≤(N:ℤ)^8 :=
    le_trans (by omega : (s:ℤ)≤N) (le_self_pow₀ (by omega) (by decide))
  have ha₀ : 0<a := by unfold a;positivity
  have hd₀ : 0<d := by unfold d;positivity
  have ha₁ : a≤(N:ℤ)^3 := calc
    _ ≤ (N:ℤ)*N*N := by unfold a;gcongr;omega
    _ = _ := by ring
  have hb₁ : b≤(N:ℤ)^10 := calc
    _ ≤ 2*(N:ℤ)*((N:ℤ)^8+(N:ℤ)^8) := by unfold b;gcongr
    _ = 4*(N:ℤ)^9 := by ring
    _ ≤ _ := by rw [pow_succ' (N:ℤ) 9];gcongr;omega
  have hd₁ : d≤(N:ℤ)^10 := calc
    _ ≤ (N:ℤ)*N*(N:ℤ)^8 := by unfold d;gcongr;omega
    _ = _ := by ring
  have hp₁ : |P|≤(N:ℤ)^13 := by
    have h₁ : |j|≤(N:ℤ)^12 := by rw [← Int.natCast_natAbs];exact_mod_cast hj
    have h₂ : |(D:ℤ)*R|≤(N:ℤ)^12 := by
      rw [abs_of_nonneg (by positivity)]
      calc
        _ ≤ (N:ℤ)*(N:ℤ)^8 := by gcongr
        _ = (N:ℤ)^9 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
    unfold P
    apply (abs_add_le ..).trans
    rw [abs_mul (2:ℤ),abs_of_pos (by decide : 0<(2:ℤ))]
    apply le_trans (by omega : |(D:ℤ)*R|+2*|j| ≤ 3*(N:ℤ)^12)
    rw [pow_succ' (N:ℤ) 12]
    gcongr;omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := sizes hk₀ ha₀ ha₁ hb₁ hd₀ hd₁ hp₁
  have h₆ : z*(a*U^2-b*U*V-j*V^2)=r*(-d*U-P*V) := by
    rw [neg_mul];exact he
  have h₇ : a*P^2+b*P*d-j*d^2=0 := h
  have hb₀ : d<b := by unfold d b;rw [mul_add];exact lt_add_of_pos_left _ (by positivity)
  have hp : P*(4*(a*P+b*d)-2*d^2)<0 := by
    have hz : 4*j=2*P-d := by unfold P d;ring
    have hz' := congrArg (fun q => q*d^2) hz
    linarith only [h₇,hz',show 0<d^3 by positivity]
  have hp₀ : P<0 := by
    by_contra! hp'
    apply hp.not_ge
    apply mul_nonneg hp'
    nlinarith only [mul_nonneg ha₀.le hp',mul_lt_mul_of_pos_right hb₀ hd₀,sq_nonneg d]
  have hp₂ : 0<a*P+b*d := by
    by_contra! hp'
    exact hp.not_ge (mul_nonneg_of_nonpos_of_nonpos hp₀.le (by linarith only [hp',sq_nonneg d]))
  rcases straight h₆ hu hv h₇ with h₈|h₈
  · exact ⟨-P,d,0,hd₀,h₁,neg_pos.mpr hp₀,h₂,le_refl 0,by positivity,h₈⟩
  exact ⟨a*P+b*d,a*d,d^2,mul_pos ha₀ hd₀,h₃,hp₂,h₄,sq_nonneg _,h₅,h₈⟩

theorem regular_signed {N H X Y b s R d t : ℕ} {E W j T g U V : ℤ}
    (hn : 100≤N) (hn' : N^100000000≤H) (hav : A211384Bridge.Avoid X H) (hx : X=Y+1)
    (hb : 0<b) (hb' : b≤N)
    (hd : 0<d) (hd' : d≤N^2) (hs : 0<s) (hs' : s≤N) (hr : 0<R) (hr' : R≤N^8)
    (hj : j.natAbs≤N^12) (ht' : t≤N*H) (ht₀ : T.natAbs=t)
    (hEW : (E=(Y:ℤ) ∧ W=(H:ℤ)) ∨ (E= -(X:ℤ) ∧ W= -(H:ℤ)))
    (her : (b*E+T)*R+s*b*T*(W+1)=s*W*T^2)
    (hu : T=g*U) (hv : b*(W+1)=g*V) (he : g*quad d (b*s) R j U V=b*lin d R j U V) :
    res d (b*s) R j≠0 := by
  intro h
  have hk : N≤N^2 := Nat.le_self_pow (by decide) _
  have hK : N≤N^3 := Nat.le_self_pow (by decide) _
  have hK' : 0<N := by omega
  have h₀ : 0<H := (pow_pos hK' _).trans_le hn'
  have h₁ : b*s≤N^2 := by rw [sq];gcongr
  have h₂ : (g:ℤ)*(2*d*((b*s:ℕ):ℤ)*U^2-2*d*(((b*s:ℕ):ℤ)+R)*U*V-j*V^2)=
      b*(-(2*d*R*U)-(d*R+2*j)*V) := by
    unfold quad lin at he
    push_cast
    linear_combination he
  have h₃ : 2*d*((b*s:ℕ):ℤ)*(d*R+2*j)^2+2*d*(((b*s:ℕ):ℤ)+R)*(d*R+2*j)*(2*d*R)-j*(2*d*R)^2=0 := by
    unfold res at h
    push_cast
    exact h
  obtain ⟨x,y,w,hy,hy',hx₀,hx',hw,hw',h₄⟩ := slope (hn.trans hk) hd hd'
    (Nat.mul_pos hb hs) h₁ hr (hr'.trans (Nat.pow_le_pow_left hk 8))
    (hj.trans (Nat.pow_le_pow_left hk 12)) hu hv h₂ h₃
  have h₅ : (N^3)^10000≤H := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hK' (by decide)).trans hn'
  have h₆ : b*R ≤ (N^3)^8 := calc
    _ ≤ N*N^8 := Nat.mul_le_mul hb' hr'
    _ ≤ _ := by rw [←pow_succ',←pow_mul];exact Nat.pow_le_pow_right hK' (by decide)
  have h₇ : |T| ≤ ((N^3:ℕ):ℤ)*H := by
    rw [← Int.natCast_natAbs,ht₀]
    exact_mod_cast ht'.trans (Nat.mul_le_mul_right H hK)
  have h₈ : 0<(b:ℤ)*x := by positivity
  have h₉ : ∀ f : ℤ, 0≤f → f≤((N^2:ℕ):ℤ)^32 → (b:ℤ)*f≤((N^3:ℕ):ℤ)^32 := by
    intro f hf hf'
    push_cast at hf' ⊢
    calc
      _ ≤ (N:ℤ)*((N:ℤ)^2)^32 := by gcongr
      _ ≤ _ := by rw [←pow_mul,←pow_succ',←pow_mul];exact pow_le_pow_right₀ (by omega) (by decide)
  have h₁₀ : y ≤ ((N^3:ℕ):ℤ)^32 := hy'.trans (by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by omega) (by decide)) _)
  have h₁₁ := h₉ x hx₀.le hx'
  have h₁₂ := h₉ w hw hw'
  have h₁₃ : |y*T-b*x*W|≤2*((N^3:ℕ):ℤ)^32 := by
    rw [abs_le]
    constructor <;> nlinarith only [h₄,h₁₁,h₁₂,h₈,show 0≤(b:ℤ)*w by positivity]
  have hb₀ : (b:ℤ) ≤ ((N^3:ℕ):ℤ) := by exact_mod_cast hb'.trans hK
  have hr₀ : (b*R:ℕ)>0 := by positivity
  have hk₀ := hn.trans hK
  have ht₁ : |(b:ℤ)*((H:ℤ)+1)| ≤ ((N^3:ℕ):ℤ)*((H:ℤ)+1) := by
    rw [abs_of_pos (by positivity)]
    gcongr
  rcases hEW with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply eliminate hk₀ h₅ hav hs (hs'.trans hK) hr₀ h₆ h₇ _ hy h₁₀ h₈ h₁₁ h₁₃
    rw [Nat.cast_mul, mul_right_comm (b:ℤ) (R:ℤ),mul_comm _ (R:ℤ)]
    apply error (ε:=-(b:ℤ)) (δ:=(b:ℤ)*((H:ℤ)+1)) (by omega) (by omega)
      (by omega) (by exact_mod_cast hr'.trans (Nat.pow_le_pow_left hK 8))
      (by omega) (by omega) h₇ (by rw [abs_neg,abs_of_nonneg (by positivity)];exact hb₀) ht₁
    rw [show (b:ℤ)*X+T+ -(b:ℤ)=b*Y+T by
      rw [hx,Nat.cast_add,Nat.cast_one];ring]
    linear_combination her
  have h₁₄ : |y*(-T)-b*x*H|≤2*((N^3:ℕ):ℤ)^32 := by
    rw [show y*(-T)-b*x*H= -(y*T-b*x*(-(H:ℤ))) by ring,abs_neg]
    exact h₁₃
  apply eliminate hk₀ h₅ hav hs (hs'.trans hK) hr₀ h₆ (by rwa [abs_neg] : |-T|≤_) _
    hy h₁₀ h₈ h₁₁ h₁₄
  rw [Nat.cast_mul,mul_right_comm (b:ℤ),mul_comm _ (R:ℤ)]
  apply error (ε:=0) (δ:=(b:ℤ)*(-(H:ℤ)+1)) (by omega) (by omega) (by omega)
    (by exact_mod_cast hr'.trans (Nat.pow_le_pow_left hK 8)) (by omega) (by omega)
    (by rwa [abs_neg]) (by rw [abs_zero];omega) (by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(b:ℤ))]
      exact mul_le_mul hb₀ (by rw [abs_le];omega) (abs_nonneg _) (by positivity))
  linear_combination -her


end A211384ABC.DivGap
#print axioms A211384ABC.DivGap.regular_signed
