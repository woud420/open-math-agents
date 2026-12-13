import A211384BoxPell
import A211384ABCPellBaseSizes

/-!
# A pure Chebyshev factor for both terminal roots

With the two root choices, take F=fₘ or F=fₘ₋₁ respectively.
At a zero of this Chebyshev polynomial the normalized recurrence
has period m or m−1. Both cases imply V=0. Using either pure
Chebyshev factor gives a Pell equation with small additive term.
-/

namespace A211384BoxPell
set_option maxHeartbeats 2000000
variable {H P c A B α β u v r s Q E L d V : ℤ}

private theorem second_product (h : u*v=P+2*c)
    (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2)
    (he : c*E*Q=(v*s-c*r)*(B*u*(v*s-c*r)+c*(A-B)*s))
    (hl : c*L*Q=s*(B*v*s+c*(A-B)*r))
    (hv : A*(d*V+c*L+E)=c*L*E+A*B) :
    ∃ J : ℤ, A*d*c*Q^2*V=s*J ∧ ∀ g : ℤ, g∣s → g∣J →
        g∣c*Q^2*B*(A*P+c*(3*A-B)) := by
  let T := B*v*s+c*(A-B)*r
  let R := B*v*P*s+c*A*v*s-c*r*(B*P+c*(A+B))
  have h₀ : c*E*Q=c*B*Q+s*R := by
    unfold R
    rw [he,hQ]
    linear_combination B*s*(v*s-2*c*r)*h
  let J := T*(c*E*Q-c*A*Q)-A*Q*R
  have hJ : A*d*c*Q^2*V=s*J := by
    change c*L*Q=s*T at hl
    unfold J
    linear_combination c*Q^2*hv+c*(E-A)*Q*hl-A*Q*h₀
  let δ := B*(A*P+c*(3*A-B))
  have hR : J = r*Q*c*δ + s*
      (B*v*c*(B*Q-A*Q) + T*R - A*Q*(B*v*P+c*A*v)) := by
    unfold J
    rw [h₀]
    unfold R T δ
    ring
  refine ⟨J,hJ,?_⟩
  intro g hg hj
  have h₁ : g∣ r*Q*c*δ := by
    rw [hR] at hj
    exact (dvd_add_left (dvd_mul_of_dvd_left hg _)).mp hj
  have h₂ : g∣ Q-c*u*r^2 := by
    rw [hQ,show c*u*r^2-(P+2*c)*r*s+v*s^2-c*u*r^2=s*(v*s-(P+2*c)*r) by ring]
    exact dvd_mul_of_dvd_left hg _
  have h₃ := (dvd_add (dvd_mul_of_dvd_right h₁ (c*u*r))
    (dvd_mul_of_dvd_right h₂ (c*Q*δ)))
  unfold δ at h₃
  convert h₃ using 1
  ring

private theorem base_lower (hc : 2≤c) (hp : 8*c≤P) (i : ℕ) :
    P^i ≤ 4^(i+1)*f P c (i+2)^2 := by
  have hp₀ : 0<P := by omega
  have hh (j : ℕ) : P*f P c (j+1) ≤ 4*f P c (j+3) := by
    have h₀ := (positive hc hp j).2.2
    have h₁ := (positive hc hp (j+1)).2.2
    have h₂ : 0 < coeff P c (j+1) := by rcases pair P c j with h|h <;> omega
    have h₃ : 0 < f P c (j+1) := (positive hc hp j).2.1
    have h₄ := mul_le_mul_of_nonneg_left h₀ h₂.le
    have h₅ := congrArg (·*f P c (j+1)) (mul_pair P c j)
    have h₆ : f P c (j+2)=coeff P c j*f P c (j+1)-c*f P c j := by rw [f]
    have h₇ : f P c (j+3)=coeff P c (j+1)*f P c (j+2)-c*f P c (j+1) := by rw [f]
    nlinarith only [h₄,h₅,h₁,h₇,congrArg (coeff P c (j+1)*·) h₆,
      mul_nonneg (by omega : 0≤c) h₃.le]
  induction i using Nat.twoStepInduction with
  | zero => norm_num [f,coeff]
  | one =>
    have h₀ := hh 0
    norm_num [f,coeff] at h₀ ⊢
    nlinarith
  | more i ih _ =>
    have h := pow_le_pow_left₀ (show 0 ≤ P*f P c (i+2) from
      mul_nonneg hp₀.le (positive hc hp (i+1)).2.1.le) (hh (i+1)) 2
    rw [pow_add,show i+2+1=i+1+2 by omega,pow_add 4]
    rw [mul_pow,mul_pow] at h
    calc
      _ ≤ (4^(i+1)*f P c (i+2)^2)*P^2 := mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = 4^(i+1)*(P^2*f P c (i+2)^2) := by ring
      _ ≤ 4^(i+1)*(4^2*f P c (i+1+3)^2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

private theorem base_growth {i m : ℕ} (hc : 2≤c) (hp : (100*c)^(100*m)<P)
    (hp' : 8*c≤P) (hi : 1 ≤ i) (hi' : i<m) :
    P^(10*(i-1)-1) ≤ f P c (i+1)^20 := by
  have hp₀ : 0<P := by omega
  have hh := base_lower hc hp' (i-1)
  rw [show i-1+2=i+1 by omega,Nat.sub_add_cancel hi] at hh
  by_cases hn : i=1
  · rw [hn]; norm_num [f,coeff]
  have hsmall : (4:ℤ)^(i*10) ≤ P := by
    exact ((pow_le_pow_left₀ (by decide) (by omega : (4:ℤ)≤100*c) _).trans
      (pow_le_pow_right₀ (by omega) (by omega : i*10≤100*m))).trans hp.le
  have h := pow_le_pow_left₀ (by positivity) hh 10
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul,mul_comm (i-1)] at h
  apply le_of_mul_le_mul_left _ hp₀
  rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have hs := (positive hc hp' i).2.1
  exact h.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))

private theorem setup {i m : ℕ} {D : ℤ} {z : ℕ → ℤ}
    (hc : 2≤c) (ha : 0<A) (hab : A<B) (hb : B≤4*c^2) (hm : 3 ≤ m)
    (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ i : ℕ, z (i+2)=P*z (i+1)-c^2*z i+(A+B)*c^(i+2))
    (he : z m=E*c^m) (hl : z (m-1)=L*c^m)
    (hv : A*(d*V+c*L+E)=c*L*E+A*B) (hd : 0<d) (hd' : d≤c)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hC : c=H*d) (hh : 2≤H)
    (hi : (α=A ∧ m=i+1 ∧ D=A*d*(c^i)^2) ∨ (α=B ∧ m=i+2 ∧ D=A*d*c*(c^i)^2)) :
    ∃ J : ℤ, D*V=f P c (i+1)*J ∧ ∀ g : ℤ, g∣f P c (i+1) → g∣J → g^10≤P := by
  let u := coeff P c (i+1)
  let v := coeff P c i
  let s := f P c (i+1)
  let r := f P c i
  let Q := c^i
  have huv : u*v=P+2*c := (mul_comm ..).trans (mul_pair P c i)
  have hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2 := norm_id P c i
  have hc₀ : c ≠ 0 := by omega
  rcases hi with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have h₃ : z (i+1)=c*s*(α*v*s+c*(B-α)*r) ∧ z i=c*r*(B*u*r+(α-B)*s) :=
      orbit h₀ h₁ hz i
    rw [Nat.add_sub_cancel,pow_succ] at hl
    rw [pow_succ] at he
    have he' : E*Q=s*(α*v*s+c*(B-α)*r) := by
      apply mul_left_cancel₀ hc₀
      unfold Q
      linear_combination h₃.1-he
    have hl' : c*L*Q=c*r*(B*u*r+(α-B)*s) := by
      unfold Q
      linear_combination h₃.2-hl
    obtain ⟨J,hJ,hg⟩ := product₁_scaled hQ he' hl' hv
    exact ⟨J,hJ,fun g hg₁ hg₂ =>
      common_wide (i:=i) hc hh hC hA hB hb hd hd' (by omega) hp rfl (.inl rfl)
        (by decide : (0:ℤ)<1) (by omega) hg₁ (by simpa using hg g hg₁ hg₂)⟩
  have hz' (j : ℕ) : z (j+2)=P*z (j+1)-c^2*z j+(α+A)*c^(j+2) := by rw [add_comm α A,hz]
  have h₃ : z (i+2)=c*(v*s-c*r)*(α*u*(v*s-c*r)+c*(A-α)*s) ∧
      z (i+1)=c*s*(α*v*s+c*(A-α)*r) := by
    have h := orbit h₀ h₁ hz' (i+1)
    dsimp only at h
    rw [coeff,f] at h
    have ht := (orbit h₀ h₁ hz' i).1
    exact ⟨h.1,ht⟩
  rw [show i+2-1=i+1 by omega,pow_add] at hl
  rw [pow_add] at he
  have he' : c*E*Q=(v*s-c*r)*(α*u*(v*s-c*r)+c*(A-α)*s) := by
    apply mul_left_cancel₀ hc₀
    unfold Q
    linear_combination h₃.1-he
  have hl' : c*L*Q=s*(α*v*s+c*(A-α)*r) := by
    apply mul_left_cancel₀ hc₀
    unfold Q
    linear_combination h₃.2-hl
  obtain ⟨J,hJ,hg⟩ := second_product huv hQ he' hl' hv
  refine ⟨J,hJ,?_⟩
  intro g h₁ h₂
  have h₃ := hg g h₁ h₂
  have hp' : (100*c)^(100*(i+1)) < P :=
    (pow_le_pow_right₀ (by omega : 1≤100*c) (by omega : 100*(i+1)≤100*(i+2))).trans_lt hp
  have h₄ : g ∣ c*α^2*v*Q^2*(A*P+3*c*A-c*α) := by
    convert dvd_mul_of_dvd_left h₃ (α*v) using 1
    ring
  exact common_wide (i:=i) hc hh hC hA hB hb hd hd' (by omega) hp' rfl (.inl rfl)
    (by omega : 0<c) le_rfl h₁ h₄

private def Conclusion (P V A α m : ℕ) : Prop :=
  ∃ D J F G U N w : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ 0<w ∧ w∣U ∧ w∣N ∧
    U*F^2+N=G^2 ∧ D*V=F*J ∧ (U/w*N)^10 ≤ P^21 ∧ P^2 ≤ 2*U ∧ D^10 ≤ P ∧
    (F.gcd J)^10 ≤ P ∧ P^(10*(m-3)-1) ≤ F^20 ∧ D^25 ≤ P ∧ (U/w*N)^100 ≤ P^201 ∧
    (α=A → P^(10*(m-2)-1) ≤ F^20)

private theorem output {P V D J F G U N w : ℤ} {p v A α m : ℕ}
    (hp : P=p) (hv : V=v)
    (hD : 0<D) (hF : 0<F) (hU : 0<U) (hN : 0<N) (hV : 0<V)
    (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (h₁ : U*F^2+N=G^2) (h₂ : D*V=F*J)
    (h₃ : (U/w*N)^10 ≤ P^21) (h₄ : P^2 ≤ 2*U)
    (hg : ∀ g : ℤ, g∣F → g∣J → g^10≤P)
    (h₅ : P^(10*(m-3)-1) ≤ F^20) (h₆ : D^25 ≤ P)
    (h₇ : (U/w*N)^100 ≤ P^201) (h₈ : (α:ℤ)=A → P^(10*(m-2)-1) ≤ F^20) :
    Conclusion p v A α m := by
  have hD' : D^10 ≤ P := (pow_le_pow_right₀ (by omega) (by decide : 10≤25)).trans h₆
  have hJ : 0<J := pos_of_mul_pos_right
    (show 0<F*J by rw [← h₂]; positivity) hF.le
  have hG : G ≠ 0 := by
    have h : 0<G^2 := by rw [←h₁]; positivity
    exact fun h₅ => by simp [h₅] at h
  obtain ⟨D,rfl⟩ := Int.eq_ofNat_of_zero_le hD.le
  obtain ⟨J,rfl⟩ := Int.eq_ofNat_of_zero_le hJ.le
  obtain ⟨F,rfl⟩ := Int.eq_ofNat_of_zero_le hF.le
  obtain ⟨U,rfl⟩ := Int.eq_ofNat_of_zero_le hU.le
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le hN.le
  obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le hw.le
  subst P V
  have h₀ := hg (F.gcd J) (by exact_mod_cast Nat.gcd_dvd_left F J)
    (by exact_mod_cast Nat.gcd_dvd_right F J)
  rw [←show (G.natAbs:ℤ)^2=G^2 by rw [Int.natCast_natAbs,sq_abs]] at h₁
  refine ⟨D,J,F,G.natAbs,U,N,w,by omega,by omega,by omega,Int.natAbs_pos.mpr hG,by omega,
    by omega,by omega,by exact_mod_cast hwu,by exact_mod_cast hwn,
    by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,by exact_mod_cast h₄,
    by exact_mod_cast hD',by exact_mod_cast h₀,by exact_mod_cast h₅,by exact_mod_cast h₆,
    by exact_mod_cast h₇,?_⟩
  intro h
  exact_mod_cast h₈ (by omega)

private theorem height_d {m i : ℕ} {D : ℤ}
    (hc : 2≤c) (ha : 0<A) (hab : A<B) (hb : B≤4*c^2)
    (hd : 0<d) (hd' : d≤c) (hp : (100*c)^(100*m)<P)
    (hi : (α=A ∧ m=i+1 ∧ D=A*d*(c^i)^2) ∨ (α=B ∧ m=i+2 ∧ D=A*d*c*(c^i)^2)) :
    0<D ∧ D^25 ≤ P := by
  have ha' : A ≤ (100*c)^2 := by nlinarith
  have had : A*d ≤ (100*c)^3 := by
    rw [pow_succ]
    exact mul_le_mul ha' (by omega) hd.le (sq_nonneg _)
  have h : 0<D ∧ D ≤ ((100*c)^4)*(c^i)^2 := by
    rcases hi with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
      exact had.trans (pow_le_pow_right₀ (by omega) (by decide))
    refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    rw [pow_succ]
    exact mul_le_mul had (by omega) (by omega) (by positivity)
  refine ⟨h.1,(pow_le_pow_left₀ h.1.le h.2 25).trans ?_⟩
  have hs : (100*c)^4*(c^i)^2 ≤ (100*c)^(4+i*2) := by
    rw [pow_add,pow_mul]
    gcongr;omega
  apply (pow_le_pow_left₀ (by positivity) hs 25).trans
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by omega) (by omega)).trans hp.le

private theorem assemble {i m p v a b : ℕ} {D J : ℤ}
    (hp₀ : P=p) (hv₀ : V=v) (ha₀ : A=a) (hb₀ : α=b)
    (hc : 2≤c) (ha : 0<A) (hab : A<B) (hb : B≤4*c^2)
    (hm : 3≤m) (hp : (100*c)^(100*m)<P)
    (hv : 0<V) (hd : 0<d) (hd' : d≤c)
    (hi : (α=A ∧ m=i+1 ∧ D=A*d*(c^i)^2) ∨ (α=B ∧ m=i+2 ∧ D=A*d*c*(c^i)^2))
    (hJ : D*V=f P c (i+1)*J) (hg : ∀ g : ℤ, g∣f P c (i+1) → g∣J → g^10≤P) :
    Conclusion p v a b m := by
  let u := coeff P c (i+1)
  let t := coeff P c i
  let Q := c^i
  let U := P^2-4*c^2
  let N := 4*c*u*Q
  have hi₀ : i<m := by omega
  have hp' : 8*c ≤ P := by
    have := (le_self_pow₀ (show 1≤100*c by omega) (by omega : 100*m≠0)).trans hp.le
    omega
  have hp₁ : 1≤P := by omega
  have hut : u*t=P+2*c := (mul_comm ..).trans (mul_pair P c i)
  have hu : 0<u := by unfold u; rcases pair P c i with h|h <;> omega
  have hU : 0<U := by
    unfold U
    nlinarith only [pow_le_pow_left₀ (by positivity) hp' 2,show 0<c^2 by positivity]
  have h₂ : U≤P^2 := sub_le_self _ (by positivity)
  have h₃ : P^2 ≤ 2*U := by
    unfold U
    nlinarith only [pow_le_pow_left₀ (by positivity) hp' 2,sq_nonneg c]
  have hu₁ : u∣U := by
    rw [show U=u*(t*(P-2*c)) by unfold U;rw [← mul_assoc,hut];ring]
    exact dvd_mul_right ..
  have hu₂ : u∣N := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hQ : 0<Q := by unfold Q; positivity
  have hN : 0<N := by unfold N; positivity
  have hQ' : Q≤c^(m-1) := pow_le_pow_right₀ (by omega) (by omega)
  have hx : U/u*N=4*c*Q*U := by
    unfold N
    rw [show U/u*(4*c*u*Q)=4*c*Q*(U/u*u) by ring, Int.ediv_mul_cancel hu₁]
  have ht₁ := A211384ABC.pell_base_sizes hc hm hp hQ' hQ hU h₂
  have ht₂ := A211384ABC.pell_base_sizes_hundred hc hm hp hQ' hQ hU h₂
  rw [←hx] at ht₁ ht₂
  obtain ⟨hD,hD'⟩ := height_d hc ha hab hb hd hd' hp hi
  have hF := (positive hc hp' i).2.1
  have hG := base_growth hc hp hp' (show 1 ≤ i by omega) hi₀
  refine output hp₀ hv₀ hD hF hU hN hv hu hu₁ hu₂
    (pell₁ hut (norm_id P c i)) hJ ht₁ h₃ hg ?_ hD' ht₂ ?_
  · exact (pow_le_pow_right₀ hp₁ (by omega)).trans hG
  intro h
  exact (pow_le_pow_right₀ hp₁ (by omega)).trans hG

/-- The last orbit value need only be integral, even when it is not a multiple of A. -/
theorem base_factors_scaled {z : ℕ → ℤ} {P c A B α m E L d V H : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c^2)
    (hα : α=A ∨ α=B) (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(E:ℤ)*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hv : A*(d*V+c*L+E)=c*L*E+A*B) (hv' : 0<V) (hd : 0<d) (hd' : d≤c)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hC : c=H*d) (hh : 2≤H) :
    ∃ D J F G U N w : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ 0<w ∧ w∣U ∧ w∣N ∧
      U*F^2+N=G^2 ∧ D*V=F*J ∧ (U/w*N)^10 ≤ P^21 ∧ P^2 ≤ 2*U ∧ D^10 ≤ P ∧
      (F.gcd J)^10 ≤ P ∧ P^(10*(m-3)-1) ≤ F^20 ∧ D^25 ≤ P ∧ (U/w*N)^100 ≤ P^201 ∧
      (α=A → P^(10*(m-2)-1) ≤ F^20) := by
  obtain ⟨i,D,hi⟩ : ∃ (i : ℕ) (D : ℤ),
      ((α:ℤ)=A ∧ m=i+1 ∧ D=(A:ℤ)*d*((c:ℤ)^i)^2) ∨
      ((α:ℤ)=B ∧ m=i+2 ∧ D=(A:ℤ)*d*c*((c:ℤ)^i)^2) := by
    rcases hα with h|h
    · exact ⟨m-1,_,.inl ⟨by omega,by omega,rfl⟩⟩
    exact ⟨m-2,_,.inr ⟨by omega,by omega,rfl⟩⟩
  obtain ⟨J,hJ,hg⟩ := setup (V:=(V:ℤ)) (H:=(H:ℤ)) (by exact_mod_cast hc)
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb) hm (by exact_mod_cast hp)
    h₀ h₁ hz he hl (by exact_mod_cast hv) (by exact_mod_cast hd) (by exact_mod_cast hd')
    (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast hC) (by exact_mod_cast hh) hi
  exact assemble (p:=P) (v:=V) (a:=A) (b:=α) rfl rfl rfl rfl (by exact_mod_cast hc)
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb) hm
    (by exact_mod_cast hp) (by exact_mod_cast hv') (by exact_mod_cast hd) (by exact_mod_cast hd')
    hi hJ hg

theorem base_factors {z : ℕ → ℤ} {P c A B α m E L d V H : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hα : α=A ∨ α=B) (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(A:ℤ)*E*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hv : d*V+c*L+A*E=c*L*E+B) (hv' : 0<V) (hd : 0<d) (hd' : d≤2)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hC : c=H*d) (hh : 2≤H) :
    ∃ D J F G U N w : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ 0<w ∧ w∣U ∧ w∣N ∧
      U*F^2+N=G^2 ∧ D*V=F*J ∧ (U/w*N)^10 ≤ P^21 ∧ P^2 ≤ 2*U ∧ D^10 ≤ P ∧
      (F.gcd J)^10 ≤ P ∧ P^(10*(m-3)-1) ≤ F^20 ∧ D^25 ≤ P ∧ (U/w*N)^100 ≤ P^201 ∧
      (α=A → P^(10*(m-2)-1) ≤ F^20) := by
  exact base_factors_scaled (E:=A*E) hc ha hab (by nlinarith) hα hm hp h₀ h₁ hz
    (by simpa using he) hl (by linear_combination A*hv) hv' hd (by omega) hA hB hC hh

end A211384BoxPell

#print axioms A211384BoxPell.base_factors_scaled

#print axioms A211384BoxPell.base_factors
