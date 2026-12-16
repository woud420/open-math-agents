import A211384UniversalLattice
import A211384ProngConstant

/-!
# A square bound for all windows above divisors of p−1

Take p−1 = k d, F=a(d), K=a(p−1)/F and H=scale(p).
Write a(pd)=mFX, X=a(p), Y=X−1. Set v=Q_k((p+1)d) and
R=(a((p+1)d)−a(pd))/F. Then v(mX+R)=K(XH+1).
Putting s=KH−mv gives vR=K+sX. If s>0 the integer
T=HR−m(sF+1) satisfies KT=s(R+m), so T≥1 and
(HR−m)(R+m)=mYT+T(R+m). This is effective for every k,
with neither a width hypothesis nor restrictions on the terms.

For k=2, write j=d, E=a(j+1), G=E−F. If HΔ≤2F², then
either the whole half interval is flat with width X upstairs,
or m=s=1. In the latter case r=T satisfies
  v+1=KH,  vr=F+H+1,  Δ+F=rY,  HΔ=F(F+r+1).
The upper term is Y(F+r). Divisibility by E gives
  E ∣ G |G−r| |G−H−r−1|.
The root G=H+r+1 forces r≤9 and H≤5. If j+1 is prime,
E=F+1 instead forces r=1, with no assumption Δ≤Y.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000

namespace SquareRise

variable {X Y K F H m R v s T : ℕ}

theorem arithmetic (hx : X=Y+1) (hy : Y=K*F)
    (hk : 0<K) (hf : 0<F) (hm : 0 < m) (hr : 0<R)
    (he : v*(m*X+R)=K*(X*H+1)) :
    (v*m=K*H ∧ v*R=K ∧ m=H*R) ∨
    (∃ s T, 0<s ∧ 0<T ∧ K*H=m*v+s ∧ v*R=K+s*X ∧
      H*R=m*(s*F+1)+T ∧ K*T=s*(R+m) ∧ v*T=s*(s*F+H+1)) := by
  have h₀ : v*m*X+v*R=K*H*X+K := by
    rw [mul_add,←mul_assoc,mul_add,mul_one,mul_comm X,←mul_assoc K H] at he
    exact he
  have h₁ : v*m≤K*H := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_right X h
    rw [Nat.succ_mul] at h₂
    have h₃ := Nat.le_mul_of_pos_right K hf
    omega
  rcases h₁.eq_or_lt with h|h
  · left
    rw [h] at h₀
    have h₂ : v*R=K := by omega
    have hv : 0<v := Nat.pos_of_mul_pos_right (h₂.symm ▸ hk)
    exact ⟨h,h₂,Nat.eq_of_mul_eq_mul_left hv (by rw [h,mul_left_comm,h₂,mul_comm])⟩
  right
  obtain ⟨s,hs'⟩ := Nat.exists_eq_add_of_le h.le
  have hs : 0<s := by omega
  have h₂ : v*R=K+s*X := by
    rw [hs',add_mul] at h₀
    omega
  have h₃ : K*(H*R)=K*(m*(s*F+1))+s*(R+m) := by
    rw [←mul_assoc,hs',add_mul,mul_assoc,mul_left_comm v,h₂,hx,hy]
    ring
  have h₄ : m*(s*F+1)<H*R := Nat.lt_of_mul_lt_mul_left
    (by have := Nat.mul_pos hs (show 0<R+m by omega);omega :
      K*(m*(s*F+1))<K*(H*R))
  obtain ⟨T,hT'⟩ := Nat.exists_eq_add_of_le h₄.le
  have hT : 0<T := by omega
  have h₅ : K*T=s*(R+m) := by rw [hT',mul_add] at h₃;omega
  refine ⟨s,T,hs,hT,by rw [hs',mul_comm v],h₂,hT',h₅,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [mul_left_comm K v,h₅,mul_left_comm v,mul_add v,h₂,hx,hy]
  symm
  linear_combination s*hs'

theorem large (hy : Y=K*F)
    (hf : 0<F) (hm : 0 < m) (hr : 0<R) (hs : 0<s) (ht : 0<T)
    (h₀ : H*R=m*(s*F+1)+T) (h₁ : K*T=s*(R+m)) :
    m*s*F+2≤H*R ∧ m*Y*F^3 < H*(H+F)*(R*F)^2 ∧
    m*Y+R+m ≤ (H*R-m)*(R+m) := by
  have h₂ : H*R=m*s*F+(m+T) := by rw [h₀];ring
  have h₃ : m*s*F+2≤H*R := by omega
  have h₄ : m*F<H*R := by
    have := Nat.mul_le_mul_right F (Nat.le_mul_of_pos_right m hs)
    omega
  have h₅ : m*Y+R+m ≤ (H*R-m)*(R+m) := by
    calc
      _ ≤ (m*Y+(R+m))*T := by rw [add_assoc];exact Nat.le_mul_of_pos_right _ ht
      _ = (m*F)*(K*T)+(R+m)*T := by rw [hy];ring
      _ = _ := by rw [h₁,h₂,show m*s*F+(m+T)-m=m*s*F+T by omega];ring
  refine ⟨h₃,?_,h₅⟩
  have h₆ := h₅.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have h₇ : m*Y<H*R*(R+m) := by omega
  have h₈ : (R+m)*F ≤ (H+F)*R := by
    rw [add_mul,add_mul,mul_comm F]
    omega
  have h₉ := (Nat.mul_lt_mul_of_pos_right h₇ hf).trans_le
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₈ :
      H*R*(R+m)*F ≤ H*R*((H+F)*R))
  calc
    _ = (m*Y*F)*F^2 := by ring
    _ < H*R*((H+F)*R)*F^2 := Nat.mul_lt_mul_of_pos_right h₉ (pow_pos hf _)
    _ = _ := by ring


theorem bound (hm : 0 < m) (hs : 0<s)
    (h₀ : m*s*F+2≤H*R) (h₁ : m*Y+R+m ≤ (H*R-m)*(R+m))
    (hf : 0<F) :
    (F+2)*F ≤ H*(R*F) ∧ (Y+2)*F^2 + 2*(R*F)*F ≤ H*(R*F)*(R*F+F) := by
  have h₂ : m≤H*R := le_trans
    (Nat.le_mul_of_pos_right m hs) ((Nat.le_mul_of_pos_right _ hf).trans (by omega))
  have h₃ : F+2≤H*R := by
    have := Nat.le_mul_of_pos_left F (Nat.mul_pos hm hs)
    omega
  refine ⟨by rw [←mul_assoc];exact Nat.mul_le_mul_right _ h₃,?_⟩
  have h₄ := Nat.add_le_add_right h₁ (m*(R+m))
  rw [←add_mul,Nat.sub_add_cancel h₂] at h₄
  have h₅ : Y+2+2*R ≤ H*R*(R+1) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    have h₆ : R ≤ H*R*R := Nat.le_mul_of_pos_left R (by omega)
    obtain ⟨r,hr'⟩ := Nat.exists_eq_add_of_le hm
    have h₇ := Nat.mul_le_mul_left r h₆
    have h₈ := Nat.le_mul_of_pos_left m hm
    rw [hr'] at h₄ h₈ ⊢
    nlinarith only [h₄,h₇,h₈]
  have := Nat.mul_le_mul_right (F^2) h₅
  nlinarith only [this]

variable {p k d : ℕ}

theorem window (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hd : p-1=k*d) :
    let X := a p
    let Y := a (p-1)
    let F := a d
    let K := mult k d
    let H := scale p
    let b := p*d
    let e := (p+1)*d
    let v := mult k e
    let Δ := a e-a b
    ∃ m R, 0 < m ∧ 0<R ∧ a b=m*F*X ∧ Δ=R*F ∧
      ((v*m=K*H ∧ v*Δ=Y ∧ m=H*R) ∨
      (∃ s T, 0<s ∧ 0<T ∧ K*H=m*v+s ∧ v*R=K+s*X ∧
        H*R=m*(s*F+1)+T ∧ K*T=s*(R+m) ∧ v*T=s*(s*F+H+1) ∧
        m*s*F+2≤H*R ∧ m*Y*F^3<H*(H+F)*Δ^2 ∧ m*Y+R+m≤(H*R-m)*(R+m))) := by
  intro X Y F K H b e v Δ
  have hd₀ : 0<d := Nat.pos_of_mul_pos_left (show 0<k*d by omega)
  have hk₀ : 0<k := Nat.pos_of_mul_pos_right (show 0<k*d by omega)
  have hb : 0<b := Nat.mul_pos hp.pos hd₀
  have he : b<e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) hd₀
  have hX : X=Y+1 := OMA.A211384.prime_increment p hp₀ hp
  have hY : Y=K*F := by unfold Y;rw [hd];exact mult_eq ..
  have hF : 0<F := pos _ hd₀
  have hK : 0<K := hk₀.trans_le (mult_lower hd₀ k)
  have hc : F.Coprime X := by
    apply Nat.Coprime.of_dvd_left (term_dvd (show d∣p-1 by rw [hd];exact dvd_mul_left ..))
    rw [hX]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨m,hm⟩ := hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left d p))
    (term_dvd (dvd_mul_right p d))
  rw [mul_comm _ m,←mul_assoc] at hm
  change a b=m*F*X at hm
  have hm₀ := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (hm ▸ pos _ hb : 0 < m*F*X))
  obtain ⟨R,hR⟩ := Nat.dvd_sub (term_dvd (dvd_mul_left d (p+1)))
    (term_dvd (dvd_mul_left d p))
  rw [mul_comm _ R] at hR
  change Δ=R*F at hR
  have hR₀ := Nat.pos_of_mul_pos_right
    (show 0<R*F by rw [←hR];exact Nat.sub_pos_of_lt (increasing he))
  have hl : a e=(m*X+R)*F := by
    rw [add_mul,mul_right_comm m,←hm,←hR]
    exact (Nat.add_sub_of_le (increasing he).le).symm
  have ht : k*e=p^2-1 := by
    unfold e
    rw [mul_left_comm,←hd]
    exact (by simpa using (Nat.pow_two_sub_pow_two p 1).symm)
  have hv : v*(m*X+R)=K*(X*H+1) := by
    apply Nat.eq_of_mul_eq_mul_right hF
    rw [mul_assoc,←hl,mul_right_comm K,←hY]
    unfold v
    rw [←mult_eq,ht]
    exact (scale_eq hp hp₀ hu).2
  refine ⟨m,R,hm₀,hR₀,hm,hR,?_⟩
  rcases arithmetic hX hY hK hF hm₀ hR₀ hv with ⟨h₀,h₁,h₂⟩|⟨s,T,hs,ht,h₀,h₁,h₂,h₃,h₄⟩
  · exact .inl ⟨h₀,by rw [hR,←mul_assoc,h₁,←hY],h₂⟩
  right
  refine ⟨s,T,hs,ht,h₀,h₁,h₂,h₃,h₄,?_⟩
  rw [hR]
  exact large hY hF hm₀ hR₀ hs ht h₂ h₃


private theorem flat {j : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hj : p-1=2*j)
    (hvΔ : mult 2 (p*j+j)*(a (p*j+j)-a (p*j))=a (p-1)) :
    let b := p*j
    let e := b+j
    let v := mult 2 e
    let Y := a (p-1)
    let K := mult 2 j
    let H := scale p
    let Δ := a e-a b
    a (p*(p-1))+a p=a (p^2) ∧ v∣K.gcd (H+1) ∧ 2≤v ∧ v*Δ=Y ∧
      ∀ t, b≤t → t≤e → mult 2 t=v := by
  intro b e v Y K H Δ
  obtain ⟨hb₁,he₁,he₂⟩:=half_indices hp₀ hj
  have hD : p*j∣p*(p-1) := by rw [←hb₁];exact dvd_mul_left ..
  have he : p-1∣p*j+j := by rw [←he₂];exact dvd_mul_left ..
  have hE : p*j+j∣p^2-1 := by rw [←he₁];exact dvd_mul_left ..
  have hle : p*j<p*j+j := by omega
  obtain ⟨L,hL,_,hEq⟩ := A211384Prong.opposite hp hp₀ hu (dvd_mul_right p j) hD he hE hle
  have h₀ : a (p^2-1)/a (p*j+j) = mult 2 (p*j+j) := by rw [←he₁];rfl
  rw [h₀,hvΔ] at hL
  have hl : L=0 := by
    by_contra! hh
    have := Nat.mul_pos (pos _ hp.pos) (Nat.pos_of_ne_zero hh)
    omega
  obtain ⟨hUV,_,_,hW⟩ := hEq hl
  rw [←hb₁,←he₁] at hUV
  exact ⟨hW,A211384Prong.constant hp hp₀ hu hj hW hUV⟩

theorem half {j : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hj : p-1=2*j) :
    let b := p*j
    let e := b+j
    let v := mult 2 e
    let Y := a (p-1)
    let F := a j
    let K := mult 2 j
    let H := scale p
    let Δ := a e-a b
    (a (p*(p-1))+a p=a (p^2) ∧ v∣K.gcd (H+1) ∧ 2≤v ∧ v*Δ=Y ∧
      ∀ t, b≤t → t≤e → mult 2 t=v) ∨
    ((F+2)*F ≤ H*Δ ∧ (Y+2)*F^2 + 2*Δ*F ≤ H*Δ*(Δ+F)) := by
  intro b e v Y F K H Δ
  have hw := window hp hp₀ hu hj
  rw [show (p+1)*j=p*j+j by ring] at hw
  obtain ⟨m,R,hm,hr,hb,hΔ,h⟩ := hw
  rcases h with ⟨_,hvΔ,_⟩|⟨s,T,hs,_,_,_,_,_,_,h₀,_,h₁⟩
  · exact .inl (flat hp hp₀ hu hj hvΔ)
  right
  rw [show Δ=R*F from hΔ]
  exact bound hm hs h₀ h₁ (pos j (by omega))


/-- With no hypothesis on the total width of the square, a half rise below
twice the F²/H threshold forces either a constant interval or a rigid
parametrization. In the second case r divides F+H+1. -/
theorem short {j : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hj : p-1=2*j)
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2) :
    let b := p*j
    let e := b+j
    let v := mult 2 e
    let Y := a (p-1)
    let F := a j
    let K := mult 2 j
    let H := scale p
    let Δ := a e-a b
    (a (p*(p-1))+a p=a (p^2) ∧ v∣K.gcd (H+1) ∧ 2≤v ∧ v*Δ=Y ∧
      ∀ t, b≤t → t≤e → mult 2 t=v) ∨
    (∃ r, 0<r ∧ a b=F*a p ∧ a e=Y*(F+r) ∧ v+1=K*H ∧
      v*r=F+H+1 ∧ Δ+F=r*Y ∧ H*Δ=F*(F+r+1)) := by
  intro b e v Y F K H Δ
  have hf : 0<F := pos j (by omega)
  have hy : Y=K*F := by unfold Y;rw [hj];exact mult_eq ..
  have hw := window hp hp₀ hu hj
  rw [show (p+1)*j=p*j+j by ring] at hw
  obtain ⟨m,R,hm,hr,hb,hΔ,h⟩ := hw
  change a b=m*F*a p at hb
  change Δ=R*F at hΔ
  rcases h with ⟨_,hvΔ,_⟩|⟨s,T,hs',ht,h₀,h₁,h₂,h₃,h₄,h₅,_⟩
  · exact .inl (flat hp hp₀ hu hj hvΔ)
  right
  change H*Δ≤2*F^2 at hs
  change m*s*F+2≤H*R at h₅
  rw [hΔ,←mul_assoc,sq,←mul_assoc] at hs
  have h₆ := Nat.le_of_mul_le_mul_right hs hf
  have h₇ : m*s<2 := Nat.lt_of_mul_lt_mul_right (show m*s*F<2*F by omega)
  have h₈ : m=1 := by have := Nat.le_mul_of_pos_right m hs';omega
  have h₉ : s=1 := by have := Nat.le_mul_of_pos_left s hm;omega
  subst m
  subst s
  simp only [one_mul] at h₀ h₂ h₃ h₄ hb
  change K*H=v+1 at h₀
  change H*R=F+1+T at h₂
  change K*T=R+1 at h₃
  change v*T=F+H+1 at h₄
  have h₁₀ : Δ+F=T*Y := by
    rw [hΔ,hy,←mul_assoc,mul_comm T,h₃,add_mul,one_mul]
  have h₁₁ : a e=a b+Δ := (Nat.add_sub_of_le (increasing (by unfold e;omega : b<e)).le).symm
  have hx : a p=Y+1 := OMA.A211384.prime_increment p hp₀ hp
  refine ⟨T,ht,hb,?_,h₀.symm,h₄,h₁₀,?_⟩
  · rw [h₁₁,hb,hx];nlinarith only [h₁₀]
  rw [hΔ,←mul_assoc,h₂];ring


private theorem cubic {E F G r K H v : ℤ} (he : E=F+G)
    (hv : v+1=K*H) (hr : v*r=F+H+1) (hd : E∣K*F*(F+r)) :
    E∣G*(G-r)*(H+r+1-G) := by
  have hk : K*(H*r)=F+(H+r+1) := by linear_combination hr - r*hv
  have h₁ : E∣(F+(H+r+1))*F*(F+r) := by
    rw [←hk,show K*(H*r)*F*(F+r)=K*F*(F+r)*(H*r) by ring]
    exact dvd_mul_of_dvd_left hd _
  have h₂ := dvd_sub h₁ (dvd_mul_right E
    (F*(F+r)+(H+r+1-G)*(F-G+r)))
  rwa [show (F+(H+r+1))*F*(F+r)-E*(F*(F+r)+(H+r+1-G)*(F-G+r))=
      G*(G-r)*(H+r+1-G) by
    rw [he];ring] at h₂


private theorem root_bound {b c r : ℕ} (hb : 0<b) (he : r+1=b*c)
    (hd : r∣(b+1)^2) (hb' : b≤c) : r≤9 := by
  have h₀ : b^2≤r+1 := by rw [sq,he];exact Nat.mul_le_mul_left b hb'
  have h₁ : r≤(b+1)^2 := Nat.le_of_dvd (by positivity) hd
  by_contra! h
  have h₂ : 3≤b := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show b+1≤3 by omega) 2
    norm_num at this
    omega
  have h₃ : 2*b+2<r := by nlinarith only [h,h₀,h₂]
  have h₄ : (b+1)^2=r := Nat.eq_of_dvd_of_lt_two_mul (by positivity) hd
    (by nlinarith only [h₀,h₃])
  have h₅ := Nat.dvd_sub (show b∣r+1 by rw [he];exact dvd_mul_right ..)
    (dvd_mul_right b (b+2))
  rw [show r+1-b*(b+2)=2 by rw [←h₄,show (b+1)^2+1=2+b*(b+2) by ring,Nat.add_sub_cancel]] at h₅
  have := Nat.le_of_dvd (by decide : 0<2) h₅
  omega

private theorem roots {H r : ℕ} (hh : 0<H) (hr : 0<r) (hd : H∣r+1)
    (he : r∣(H+1)^2) : r≤9 ∧ H≤5 := by
  obtain ⟨c,hc⟩ := hd
  have hc' : 0<c := Nat.pos_of_mul_pos_left (show 0<H*c by omega)
  have ht : r∣(c+1)^2 := by
    have h₀ := dvd_mul_of_dvd_left he (c^2)
    rw [←mul_pow,add_mul,one_mul,←hc,show (r+1+c)^2=r*(r+2*(c+1))+(c+1)^2 by ring,
      Nat.dvd_add_right (dvd_mul_right ..)] at h₀
    exact h₀
  have hr' : r≤9 := by
    rcases le_total H c with h|h
    · exact root_bound hh hc he h
    exact root_bound hc' (hc.trans (mul_comm ..)) ht h
  refine ⟨hr',?_⟩
  by_contra! hn
  have hc₀ : c=1 := by nlinarith only [hr',hc,hn,hc',Nat.mul_le_mul_right c hn]
  rw [hc₀] at ht hc
  have := Nat.le_of_dvd (by decide : 0<(1+1)^2) ht
  norm_num at this hc
  omega

theorem gap {j : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hj : p-1=2*j)
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hn : a (p*(p-1))+a p≠a (p^2) ∨ mult 2 (p*j)≠mult 2 (p*j+j)) :
    let F := a j
    let E := a (j+1)
    let H := scale p
    let G := E-F
    let v := mult 2 (p*j+j)
    let Δ := a (p*j+j)-a (p*j)
    ∃ r, 0<r ∧ v*r=F+H+1 ∧ H*Δ=F*(F+r+1) ∧
      E∣G*Nat.dist G r*Nat.dist G (H+r+1) ∧
      (G=H+r+1 → H∣r+1 ∧ r∣(H+1)^2 ∧ r≤9 ∧ H≤5) := by
  intro F E H G v Δ
  have hk := mult_lower (by omega : 0<j) 2
  have he : E=F+G := (Nat.add_sub_of_le (increasing (Nat.lt_succ_self j)).le).symm
  rcases short hp hp₀ hu hj hs with ⟨hw,_,_,_,ht⟩|⟨r,hr,_,hy,hv,hz,_,hΔ⟩
  · exact False.elim (hn.elim (fun h => h hw) (fun h => h (ht _ le_rfl (by omega))))
  refine ⟨r,hr,hz,hΔ,?_,?_⟩
  · have hd := term_dvd (show j+1∣p*j+j by rw [←(half_indices hp₀ hj).2.2];exact dvd_mul_right ..)
    have hY : a (p-1)=mult 2 j*F := by rw [hj];exact mult_eq ..
    rw [hy,hY] at hd
    have hh := cubic (E:=(E:ℤ)) (F:=(F:ℤ)) (G:=(G:ℤ)) (r:=(r:ℤ)) (K:=(mult 2 j:ℤ))
      (H:=(H:ℤ)) (v:=(v:ℤ)) (by exact_mod_cast he) (by exact_mod_cast hv)
      (by exact_mod_cast hz) (by exact_mod_cast hd)
    have ht := Int.natAbs_dvd_natAbs.mpr hh
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ht
    rwa [show ((G:ℤ)-r).natAbs=Nat.dist G r by unfold Nat.dist;omega,
      show ((H:ℤ)+r+1-G).natAbs=Nat.dist G (H+r+1) by unfold Nat.dist;omega] at ht
  intro h
  have hd := term_dvd (show j+1∣p*j+j by rw [←(half_indices hp₀ hj).2.2];exact dvd_mul_right ..)
  have hY : a (p-1)=mult 2 j*F := by rw [hj];exact mult_eq ..
  rw [hy,hY] at hd
  have hz' : E=mult 2 j*(H*r) := by
    rw [←mul_assoc,←show v+1=mult 2 j*H from hv,add_mul,one_mul,show v*r=F+H+1 from hz,he,h];ring
  change E∣mult 2 j*F*(F+r) at hd
  rw [hz',mul_assoc (mult 2 j) F] at hd
  have ht := Nat.dvd_of_mul_dvd_mul_left (show 0 < mult 2 j by omega) hd
  have ht' : H*r ∣ E := by rw [hz'];exact dvd_mul_left ..
  have ha : H*r ∣ (H+1)*(H+r+1) := by
    have hh := dvd_add ht (dvd_mul_of_dvd_left ht' (H+1))
    have hh' := Nat.dvd_sub hh (dvd_mul_of_dvd_left ht' F)
    rwa [show F*(F+r)+E*(H+1)-E*F=(H+1)*(H+r+1) by
      rw [he,h,show F*(F+r)+(F+(H+r+1))*(H+1)=
         (H+1)*(H+r+1)+(F+(H+r+1))*F by ring,Nat.add_sub_cancel]] at hh'
  have hh : H∣r+1 := by
    have hb := (dvd_mul_right H r).trans ha
    rwa [show (H+1)*(H+r+1)=H*(H+r+2)+(r+1) by ring,Nat.dvd_add_right (dvd_mul_right ..)] at hb
  have ht : r∣(H+1)^2 := by
    have hb := (dvd_mul_left r H).trans ha
    rwa [show (H+1)*(H+r+1)=(H+1)^2+(H+1)*r by ring,Nat.dvd_add_left (dvd_mul_left ..)] at hb

  exact ⟨hh,ht,roots (scale_eq hp hp₀ hu).1 hr hh ht⟩


private theorem linear {F H v K r : ℕ} (hh : 0<H) (hr : 0<r) (hv : 2≤v)
    (hc : 3∣F) (h₈ : 2≤K) (h₀ : v+1=K*H) (h₁ : v*r=F+H+1)
    (h₂ : F+1∣K*F*(F+r)) : r=1 := by
  by_contra! h
  have h₃ : 2≤r := by omega
  have h₄ : F+1∣K*(r-1) := by
    have h₅ := dvd_mul_left (F+1) (K*F)
    have h₆ := Nat.dvd_sub h₂ h₅
    rw [←Nat.mul_sub,show F+r-(F+1)=r-1 by omega,mul_comm K,mul_assoc] at h₆
    exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).dvd_of_dvd_mul_left h₆
  have h₅ : 0<K := Nat.pos_of_mul_pos_right (show 0<K*H by omega)
  have h₆ := Nat.le_of_dvd (Nat.mul_pos h₅ (show 0<r-1 by omega)) h₄
  have h₇ : K*H*r=F+H+1+r := by rw [←h₀,add_mul,one_mul,h₁]
  have h₉ : H=1 := by
    by_contra! hh'
    have h₁₀ := Nat.mul_le_mul_right (H-1) h₈
    have h₁₁ := Nat.mul_le_mul_right r h₁₀
    have h₁₂ := Nat.mul_le_mul_right r (show 1≤H-1 by omega)
    have h₁₄ := Nat.sub_add_cancel (show 1≤H by omega)
    rw [Nat.mul_sub,mul_one] at h₆
    have h₁₅ := congrArg (fun x => K*x*r) h₁₄
    have h₁₆ := Nat.mul_le_mul_right (H-1) h₃
    have h₁₇ : F+1+K≤K*r := by omega
    nlinarith only [h₁₁,h₁₂,h₁₅,h₁₇,h₇,h₁₆,h₁₄,h₈,hh]
  subst H
  rw [mul_one] at h₀ h₇
  have h₁₀ : K*(r-1)=F+1 := by
    apply Nat.eq_of_dvd_of_lt_two_mul (by exact ne_of_gt (show 0<K*(r-1) by omega)) h₄
    have h₁₁ := Nat.mul_le_mul_right r hv
    rw [Nat.mul_sub,mul_one]
    omega
  rw [Nat.mul_sub,mul_one] at h₁₀
  have h₁₁ : v=r := by omega
  rw [h₁₁,←sq] at h₁
  have hh₀ : r^2%3=0 ∨ r^2%3=1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt r (by decide : 0<3)
    interval_cases r%3 <;> decide
  omega

theorem prime_pair {j : ℕ} (hp : p.Prime) (hp₀ : 5≤p) (hu : Bad (p^2)) (hj : p-1=2*j)
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2) (hq : (j+1).Prime)
    (hn : a (p*(p-1))+a p≠a (p^2) ∨ mult 2 (p*j)≠mult 2 (p*j+j)) :
    let F := a j
    let H := scale p
    let v := mult 2 (p*j+j)
    let Δ := a (p*j+j)-a (p*j)
    v=F+H+1 ∧ mult 2 j*H=F+H+2 ∧ H*Δ=F*(F+2) ∧ Δ+F=a (p-1) := by
  intro F H v Δ
  have hp₁ : 3≤p := by omega
  have he : a (j+1)=F+1 := by
    simpa only [Nat.add_sub_cancel] using OMA.A211384.prime_increment (j+1) (by omega) hq
  have hv₀ : 2≤v := mult_lower (by omega : 0<p*j+j) 2
  have hc : 3∣F := (show 3∣a 2 by decide).trans
    (term_dvd (show 2∣j by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega);omega))
  rcases short hp hp₁ hu hj hs with ⟨hw,_,_,_,ht⟩|⟨r,hr,_,hy,hv,hz,hΔ,ht⟩
  · exact False.elim (hn.elim (fun h => h hw) (fun h => h (ht _ le_rfl (by omega))))
  have hd := term_dvd (show j+1∣p*j+j by rw [←(half_indices hp₁ hj).2.2];exact dvd_mul_right ..)
  have hY : a (p-1)=mult 2 j*F := by rw [hj];exact mult_eq ..
  rw [hy,hY,he] at hd
  have h₀ := linear (scale_eq hp hp₁ hu).1 hr hv₀ hc (mult_lower (by omega : 0<j) 2) hv hz hd
  subst r
  rw [mul_one] at hz
  rw [one_mul] at hΔ
  exact ⟨hz,hv.symm.trans (by rw [hz]),ht,hΔ⟩


/-- A large width upstairs and a nonincreasing endpoint quotient force
the stronger half rise. If that rise fails, the quotient must increase by
at least K−1. -/
theorem wide {j : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p≠a (p^2)) :
    let b := p*j
    let e := b+j
    let K := mult 2 j
    let H := scale p
    let F := a j
    let Δ := a e-a b
    2*F^2<H*Δ ∨ (mult 2 b+K ≤ mult 2 e+1 ∧ a b=F*a p) := by
  intro b e K H F Δ
  have hf : 0<F := pos j (by omega)
  have hx := pos _ hp.pos
  have hX := OMA.A211384.prime_increment p hp₀ hp
  have hY : a (p-1)=K*F := by rw [hj];exact mult_eq ..
  have hc : (a (p-1)).Coprime (a p) := by rw [hX];simp
  have hd := hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (p-1) p))
    (term_dvd (dvd_mul_right p (p-1)))
  have hb : 2*b=p*(p-1) := (half_indices hp₀ hj).1
  have hl := increasing (show p*(p-1)<p^2-1 by
    rw [Nat.mul_sub,mul_one,←sq]
    have := Nat.le_self_pow (by decide : 2≠0) p
    omega)
  rcases lt_or_ge (2*F^2) (H*Δ) with h|h
  · exact .inl h
  rcases short hp hp₀ hu hj h with ⟨h₀,_⟩|⟨r,hr,h₀,_,h₁,_⟩
  · exact False.elim (hw h₀)
  have hz : a (p*(p-1))=mult 2 b*(F*a p) := by rw [←hb,mult_eq 2 b,h₀]
  have hu₀ : K∣mult 2 b := by
    rw [hY,hz,mul_assoc] at hd
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hf hx) hd
  have ht : a (p^2-1)=K*H*(F*a p)+a (p-1) := by
    rw [(scale_eq hp hp₀ hu).2,hY];unfold H;ring
  have hh : mult 2 b<K*H := by
    by_contra! h'
    have h₂ := Nat.mul_le_mul_right (F*a p) h'
    have h₃ := hu.2.2.2.2
    have h₄ : K*H*(F*a p) < mult 2 b*(F*a p) := by omega
    have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄) (Nat.dvd_sub
      (dvd_mul_left (F*a p) (mult 2 b)) (dvd_mul_left (F*a p) (K*H)))
    have h₆ := Nat.le_mul_of_pos_left (a p) hf
    omega
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub (dvd_mul_right K H) hu₀)
  change mult 2 e+1=K*H at h₁
  exact .inr ⟨by omega,h₀⟩


/-- In the nonconstant small-rise branch, every proper divisor of j must
obey all the product-quotient divisibilities opposite p. -/
theorem support {j : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2)) (hj : p-1=2*j)
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hn : a (p*(p-1))+a p≠a (p^2) ∨ mult 2 (p*j)≠mult 2 (p*j+j)) :
    excess j p=1 ∧
      ∀ k d, j=k*d → mult k (d*p)∣mult k d := by
  have hj₀ : 0<j := by omega
  rcases short hp hp₀ hu hj hs with ⟨hw,_,_,_,ht⟩|⟨r,hr,hb,_⟩
  · exact False.elim (hn.elim (fun h => h hw) (fun h => h (ht _ le_rfl (by omega))))
  have hc : (a j).Coprime (a p) := by
    apply Nat.Coprime.of_dvd_left (term_dvd (show j∣p-1 by rw [hj];exact dvd_mul_left ..))
    rw [OMA.A211384.prime_increment p hp₀ hp];simp
  have h₀ := excess_product j p
  rw [hc.gcd_eq_one,one_mul,mul_comm j p,hb] at h₀
  have he : excess j p=1 := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (pos _ hj₀) (pos _ hp.pos)) (h₀.symm.trans (one_mul _).symm)
  refine ⟨he,fun k d hd => ?_⟩
  simpa only [he,one_mul] using excess_factor hj₀ hp.pos hd

end SquareRise
end A211384Global
#print axioms A211384Global.SquareRise.arithmetic
#print axioms A211384Global.SquareRise.large
#print axioms A211384Global.SquareRise.bound
#print axioms A211384Global.SquareRise.window
#print axioms A211384Global.SquareRise.half
#print axioms A211384Global.SquareRise.short
#print axioms A211384Global.SquareRise.gap
#print axioms A211384Global.SquareRise.prime_pair
#print axioms A211384Global.SquareRise.wide
#print axioms A211384Global.SquareRise.support
