import A211384SixthShiftGCD

/-!
# Restrictions on the earlier pair modulo shifted multipliers

In the critical range no large divisor of mH±n can see X or X−1
in the congruence nY≡±m, unless m=n. No coprimality between the
divisor and the small coefficient m is needed.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000

variable {H X D A B c f n m T : ℕ}

private theorem transfer {q y : ℕ} (hx : n ≤ m*H)
    (hd : (q ∣ m*H+n ∧ n*y ≡ m [MOD q]) ∨
      (q ∣ m*H-n ∧ q ∣ n*y+m)) :
    q ∣ m*(y*H+1) ∧ q ∣ (m*H-n)*(m*H+n) := by
  rcases hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨?_,dvd_mul_of_dvd_right h₁ _⟩
    have h := h₁.modEq_zero_nat.mul_left y
    rw [mul_add,mul_zero] at h
    apply Nat.modEq_zero_iff_dvd.mp
    rw [show m*(y*H+1)=y*(m*H)+m by ring]
    exact ((Nat.ModEq.refl _).add h₂.symm).trans (by rwa [mul_comm n y])
  refine ⟨?_,dvd_mul_of_dvd_left h₁ _⟩
  rw [show m*(y*H+1)=y*(m*H-n)+(n*y+m) by
    nlinarith only [congrArg (y*·) (Nat.sub_add_cancel hx)]]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) h₂

private theorem residue_common {q a b : ℕ} (ha : q ∣ m*a) (hb : q ∣ b) :
    q ∣ m*(a.gcd b) := by
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd ha (dvd_mul_of_dvd_right hb _)

theorem shift_residue (p : Twisted H X D A B c f)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T) (he : n≠m)
    (hh : (2*T)^(2*T+4)<H) (hl : 1000*L (10*T^4)≤L H)
    (ht : (heightThreshold (1/(10000*T)) : ℝ) ≤ L H)
    (h₁ : 999*L H < 334*L X) (h₂ : 332*L X < 1000*L H)
    {y q : ℕ} (hy : y=X ∨ y=X-1)
    (hd : (q ∣ m*H+n ∧ n*y ≡ m [MOD q]) ∨
      (q ∣ m*H-n ∧ q ∣ n*y+m)) :
    q^34 < H := by
  have hg := p.shift_gcd hn hm hn' hm' he hh hl ht h₁ h₂
  have hh' := (Nat.le_self_pow (by omega : 2*T+4 ≠ 0) (2*T)).trans_lt hh
  have hs : n ≤ m*H := le_trans (by omega : n≤H) (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨h₃,h₄⟩ := transfer hs hd
  let R := (((X-1)*H+1)*(X*H+1)).gcd ((m*H-n)*(m*H+n))
  have hr : 0<R := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have h₅ : q ∣ m*R := by
    apply residue_common _ h₄
    apply dvd_trans h₃
    apply Nat.mul_dvd_mul dvd_rfl
    rcases hy with rfl|rfl
    · exact dvd_mul_left ..
    exact dvd_mul_right ..
  have hq := Nat.pos_of_dvd_of_pos h₅ (Nat.mul_pos hm hr)
  have h₆ := lmono hq (Nat.le_of_dvd (Nat.mul_pos hm hr) h₅)
  rw [lmul hm hr] at h₆
  have h₇ := lmono hm (show m≤10*T^4 by
    nlinarith only [hm',Nat.le_self_pow (by decide : 4≠0) T,Nat.zero_le T])
  by_contra! h
  have h₈ := lmono (Nat.lt_trans Nat.zero_lt_one p.hh) h
  rw [lpow] at h₈
  norm_num at h₈
  change 36*L R < L H at hg
  linarith only [h₆,h₇,h₈,hg,hl,lpos p.hh]

end A211384ABC.Twisted
