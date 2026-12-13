import A211384ABCPellDivMain
import A211384ABCPellDivResidue
import A211384ABCPellDivDegenerate
import A211384ABCPellDivNegRegular

/-!
# A uniform forbidden interval at rational multiples

Use the primitive ratio T / (b(W+1)) to parameterize the conic.
The positive and negative choices of W correspond to the two
consecutive products. For the negative shift on the positive side,
a sign argument suffices in place of the separation hypothesis.
-/

namespace A211384ABC.DivGap
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 120000000

private theorem primitive {T W : ℤ} (hT : T≠0) :
    ∃ g u : ℤ, ∃ v : ℕ, g≠0 ∧ T=g*u ∧ W=g*v ∧ IsCoprime u (v:ℤ) := by
  let a := Nat.gcd T.natAbs W.natAbs
  let x := T.natAbs/a
  let y := W.natAbs/a
  have ha : 0<a := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hT)
  have hx : T.natAbs=a*x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have hy : W.natAbs=a*y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have hc : IsCoprime (x:ℤ) (y:ℤ) := (Nat.coprime_div_gcd_div_gcd ha).isCoprime
  have hx' : T=(a:ℤ)*x ∨ T= -(a:ℤ)*x := by rw [neg_mul,←Nat.cast_mul,←hx];omega
  have hy' : W=(a:ℤ)*y ∨ W= -(a:ℤ)*y := by rw [neg_mul,←Nat.cast_mul,←hy];omega
  rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy'
  · exact ⟨a,x,y,by omega,hx',hy',hc⟩
  · exact ⟨-(a:ℤ),-(x:ℤ),y,by omega,by rw [neg_mul_neg];exact hx',hy',hc.neg_left⟩
  · exact ⟨a,-(x:ℤ),y,by omega,by rw [mul_neg,←neg_mul];exact hx',hy',hc.neg_left⟩
  exact ⟨-(a:ℤ),x,y,by omega,hx',hy',hc⟩

private theorem left_regular {H s R d t g u v : ℕ} {j : ℤ}
    (hH : 1≤H) (hd : 0<d) (hs : 0<s) (hr : 0<R) (ht : 1≤t)
    (hu : t=g*u) (hv : H+1=g*v)
    (he : (g:ℤ)*quad d s R j (-(u:ℤ)) v=lin d R j (-(u:ℤ)) v) :
    res d s R j≠0 := by
  apply regular_neg hH hd hs hr ht hu hv
  rw [show -(2*d*R*(-(u:ℤ)))= -2*d*R*(-(u:ℤ)) by ring]
  exact he

theorem rational_gap {N H X Y t s b D k Z : ℕ} {E W T k₀ : ℤ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hav : A211384Bridge.Avoid X H ∨ (b=1 ∧ W=H ∧ T<0))
    (hx : X=Y+1) (hx₁ : H^3≤N*X)
    (hd : 0<D) (hd' : D≤N) (hk : 0<k) (hk' : k≤N) (hkk : k₀.natAbs=k) (hz : 0<Z)
    (hmod : H^2-1∣D*(H*(X+Y)+1))
    (hprod : D*((E+1)*W+1)=(W+1)*k₀*Z^6)
    (hb : 0<b) (hb' : b≤N) (hs : 0<s) (hs' : s≤N)
    (ht : 1≤t) (ht' : t≤N*H) (hT : T.natAbs=t)
    (hEW : (E=(Y:ℤ) ∧ W=(H:ℤ)) ∨ (E= -(X:ℤ) ∧ W= -(H:ℤ)))
    (hdiv : b*E+T∣s*E*((E+1)*W+1)) : False := by
  have hh : 2≤H := le_trans (by omega : 2≤N)
    ((Nat.le_self_pow (by decide) _).trans hn')
  obtain ⟨R,hr,hr',her⟩ := rational_residue hn hn' hx hx₁ hb hb' hs hs' ht ht' hT hEW hdiv
  have hW : W.natAbs=H := by rcases hEW with h|h <;> omega
  have hmod' : W^2-1∣(D:ℤ)*(W*((E+1)+E)+1) := by
    have h₀ : 1≤H^2 := by nlinarith
    have h₁ : ((H^2-1:ℕ):ℤ)∣(D:ℤ)*(H*(X+Y)+1) := by exact_mod_cast hmod
    rw [Nat.cast_sub h₀,Nat.cast_pow,Nat.cast_one] at h₁
    rcases hEW with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show (Y:ℤ)+1=X by omega];exact h₁
    rw [neg_sq,show -(X:ℤ)+1= -(Y:ℤ) by omega,←neg_add,neg_mul_neg,add_comm (Y:ℤ)]
    exact h₁
  obtain ⟨j,hj⟩ := conic rfl her hmod'
  have hj' : j.natAbs≤N^12 := by
    have h₀ := conic_bound (N:=N) (H:=H) (by rw [←Int.natCast_natAbs,hW])
      (by exact_mod_cast hn) (by exact_mod_cast hh)
      (by exact_mod_cast hd) (by exact_mod_cast hd') (by exact_mod_cast hr)
      (by exact_mod_cast hr') (by exact_mod_cast hb) (by exact_mod_cast hb')
      (by exact_mod_cast hs) (by exact_mod_cast hs')
      (by rw [←Int.natCast_natAbs,hT];exact_mod_cast ht') hj
    rw [←Int.natCast_natAbs] at h₀
    exact_mod_cast h₀
  obtain ⟨g,u,v,hg,hu,hv,hco⟩ := primitive (W:=b*(W+1)) (show T≠0 by omega)
  have he : g*quad (b*D) (b*s) R j u v=b*lin (b*D) R j u v := by
    exact parametrize hj hu hv hg
  have hZ : res ((b*D:ℕ):ℤ) ((b*s:ℕ):ℤ) R j≠0 := by
    rcases hav with hav | ⟨hb₀,hW₀,hT₀⟩
    · apply regular_signed hn hn' hav hx hb hb' (by positivity)
        (by rw [sq];gcongr) hs hs' hr hr' hj' ht' hT hEW her hu hv
      simp only [Nat.cast_mul]
      exact he
    subst b
    rw [one_mul,one_mul]
    rw [Nat.cast_one,one_mul,hW₀] at hv
    rw [Nat.cast_one,one_mul,one_mul,one_mul] at he
    have hg₀ : 0<g := pos_of_mul_pos_left (b:=(v:ℤ)) (by rw [←hv];omega) (by positivity)
    have hu₀ : u<0 := neg_of_mul_neg_right (by rw [←hu];exact hT₀) hg₀.le
    have h₀ : t=g.natAbs*u.natAbs := by rw [←hT,hu,Int.natAbs_mul]
    have h₁ : H+1=g.natAbs*v := by
      have h₂ := congrArg Int.natAbs hv
      rw [Int.natAbs_mul,Int.natAbs_natCast] at h₂
      omega
    apply left_regular (by omega) hd hs hr ht h₀ h₁
    rw [show (g.natAbs:ℤ)=g by omega,show -(u.natAbs:ℤ)=u by omega]
    exact he
  have hn₁ : N≤N^12 := Nat.le_self_pow (by decide) _
  have hn₂ : ((N^12)^40)^100000≤H := by
    rw [←pow_mul,←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hn'
  have ht₁ : 2*t≤N^12*H := by
    rw [pow_succ' N 11,mul_assoc]
    have : N≤N^11 := Nat.le_self_pow (by decide) _
    linarith only [Nat.mul_le_mul_right H (Nat.mul_le_mul_left N (show 2≤N^11 by omega)),ht']
  have h₂ : N*N≤N^12 := by rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide)
  have hy : X≤E.natAbs+1 := by rcases hEW with h|h <;> omega
  have h₃ : t=g.natAbs*u.natAbs := by rw [←hT,hu,Int.natAbs_mul]
  have h₄ : (b*k₀).natAbs=b*k := by rw [Int.natAbs_mul,Int.natAbs_natCast,hkk]
  refine exclude (U:=u) rfl hT (hn.trans hn₁) hn₂ hη rfl hy
    (hx₁.trans (Nat.mul_le_mul_right _ hn₁)) hb (hb'.trans hn₁)
    (Nat.mul_pos hb hd) ((Nat.mul_le_mul hb' hd').trans h₂)
    (Nat.mul_pos hb hs) ((Nat.mul_le_mul hb' hs').trans h₂) hr
    (hr'.trans (Nat.pow_le_pow_right (by omega) (by decide))) ((Nat.mul_le_mul hb' hk').trans h₂)
    h₄ (Nat.mul_pos hb hk) hz hj' ht ht₁ ?_ h₃ hu hv hW rfl ?_ hco hZ ?_
  · rw [Nat.cast_mul]
    linear_combination (b:ℤ)*her
  · simp only [Nat.cast_mul]
    exact he
  rw [Nat.cast_mul]
  linear_combination (b:ℤ)*hprod

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.rational_gap
