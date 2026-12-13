import A211384SixthError

/-!
# Depressing the cubic under a short relation between L and H

If vL=uH±w, then 2vE=uH³+(u±w)H²+(±w−vD)H−2vD.
The substitution T=3uH+u±w cancels the quadratic term. The remaining
error is positive and linear in H, with small coefficients.
-/

namespace A211384Sixth
set_option maxHeartbeats 1800000

private theorem envelope {H D u v w M : ℕ}
    (hh : 100 ≤ H) (hd : 0 < D)
    (hm : u≤M) (hn : v≤M) (hp : w≤M) :
    9*u*(u^2+u*w+w^2+3*u*v*D)*H+(u+w)^3+54*u^2*v*D ≤ 200*M^3*D*H := by
  have h₁ := Nat.pow_le_pow_left hm 2
  have h₂ := Nat.pow_le_pow_left hp 2
  have h₃ := Nat.mul_le_mul hm hp
  have h₄ := Nat.mul_le_mul_right D (Nat.mul_le_mul hm hn)
  have h₅ : u^2+u*w+w^2+3*u*v*D ≤ 6*M^2*D := by
    nlinarith only [h₁,h₂,h₃,h₄,Nat.le_mul_of_pos_right (M^2) hd]
  have h₆ := Nat.mul_le_mul_right H (Nat.mul_le_mul hm h₅)
  have h₇ := Nat.pow_le_pow_left (show u+w ≤ 2*M by omega) 3
  have h₈ := Nat.mul_le_mul_right D (Nat.mul_le_mul h₁ hn)
  have h₉ := Nat.le_mul_of_pos_right (M^3*D) (show 0<H by omega)
  have h₁₀ := Nat.le_mul_of_pos_right (M^3) hd
  nlinarith only [h₆,h₇,h₈,h₉,h₁₀,Nat.zero_le (M^3*D*H)]

private theorem positive {H D u v w : ℕ} (hd : 0 < D)
    (hu : 0<u) (hv : 0<v) (hw : w≤H) :
    9*u*(u*w)*H+3*u^2*w+w^3 <
      9*u*(u^2+w^2+3*u*v*D)*H+u^3+3*u*w^2+54*u^2*v*D := by
  have h₁ : 2*u*w ≤ u^2+w^2 := by
    rcases le_total u w with h|h
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
      rw [ha]
      nlinarith only [sq_nonneg a]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
    rw [ha]
    nlinarith only [sq_nonneg a]
  have h₂ := Nat.mul_le_mul_right (u*H) h₁
  have h₃ := Nat.mul_le_mul_right (u^2) hw
  have h₄ := Nat.mul_le_mul_right (w^2) hw
  have h₅ := Nat.le_mul_of_pos_left (u^2*H) hu
  have h₆ := Nat.le_mul_of_pos_left (w^2*H) hu
  have h₇ := Nat.mul_pos (Nat.mul_pos (pow_pos hu 2) hv) hd
  nlinarith only [h₂,h₃,h₄,h₅,h₆,h₇,Nat.zero_le (u^2*v*D*H),
    Nat.zero_le (u^3),Nat.zero_le (u*w^2),Nat.zero_le (u^3*H),Nat.zero_le (u*w^2*H)]

theorem depressed {E W H L D u v w M : ℕ} (hh : 100 ≤ H) (hd : 0 < D)
    (he : E+2*D=W+H*L) (hL : E+W+H*D=H^2*L)
    (hu : 0<u) (hv : 0<v) (hm : u≤M) (hn : v≤M) (hp : w≤M) (hr : M≤H)
    (hw : v*L=u*H+w ∨ v*L+w=u*H) :
     ∃ T R : ℕ, H ≤ T ∧ T ≤ 5*M*H ∧ 0<R ∧ R ≤ 200*M^3*D*H ∧
       T^3=54*u^2*v*E+R := by
  have he' := congrArg (fun n => 27*u^2*v*n) he
  have hL' := congrArg (fun n => 27*u^2*v*n) hL
  have h₁ := Nat.le_mul_of_pos_left H hu
  have h₂ := Nat.mul_le_mul_right H hm
  have h₃ := Nat.le_mul_of_pos_right M (show 0<H by omega)
  have h₄ := envelope hh hd hm hn hp
  rcases hw with hw|hw
  · let T := 3*u*H+u+w
    let R := 9*u*(u^2+w^2-u*w+3*u*v*D)*H+(u+w)^3+54*u^2*v*D
    have h₅ : u*w ≤ u^2+w^2 := by
      rcases le_total u w with h|h
      · nlinarith only [Nat.mul_le_mul_right w h,sq_nonneg u]
      nlinarith only [Nat.mul_le_mul_left u h,sq_nonneg w]
    refine ⟨T,R,?_,?_,?_,?_,?_⟩
    · unfold T; nlinarith only [h₁,hu,Nat.zero_le w,Nat.zero_le H]
    · unfold T; nlinarith only [h₂,h₃,hm,hp]
    · unfold R; positivity
    · apply le_trans _ h₄
      unfold R
      gcongr
      omega
    have h₆ := congrArg (fun n => 27*u^2*(H+H^2)*n) hw
    have h₇ := Nat.sub_add_cancel h₅
    have h₈ := congrArg (fun n => 9*u*n*H) h₇
    unfold T R
    nlinarith only [he',hL',h₆,h₈]
  let T := 3*u*H+u-w
  let top := 9*u*(u^2+u*w+w^2+3*u*v*D)*H+u^3+3*u*w^2+54*u^2*v*D
  let bot := 3*u^2*w+w^3
  have ht : T+w=3*u*H+u := by
    unfold T
    exact Nat.sub_add_cancel (by nlinarith only [hp,hr,h₁,hu,Nat.zero_le H])
  have h₅ : bot < top := by
    have h := positive hd hu hv (hp.trans hr)
    unfold bot top
    nlinarith only [h,Nat.zero_le (u^2*w*H)]
  refine ⟨T,top-bot,?_,?_,Nat.sub_pos_of_lt h₅,?_,?_⟩
  · nlinarith only [ht,hp,hr,h₁,hu,Nat.zero_le H]
  · nlinarith only [ht,h₂,h₃,hm,Nat.zero_le w,Nat.zero_le M]
  · apply le_trans (Nat.sub_le _ _) (le_trans _ h₄)
    unfold top
    nlinarith only [Nat.zero_le (u^2*w),Nat.zero_le (w^3)]
  have h₆ := congrArg (fun n => 27*u^2*(H+H^2)*n) hw
  have h₇ := Nat.sub_add_cancel h₅.le
  have ht' : T^3 + 3*(3*u*H+u)^2*w+w^3 =
      (3*u*H+u)^3 + 3*(3*u*H+u)*w^2 := by
    rw [←ht]
    ring
  unfold top bot at h₇ ⊢
  nlinarith only [he',hL',h₆,h₇,ht']

end A211384Sixth
