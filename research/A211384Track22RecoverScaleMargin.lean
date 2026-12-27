import A211384Track22RecoverScaleRecord

/-!
# Polynomial margins for a record on any fixed initial fraction
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem record_margin (m c : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      c*w^m < (2^(Nat.log 2 w-80000*(Nat.log 2 (Nat.log 2 w)+1)))^(m+1) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp
    (mark_log_eventually (80000*(m+1)+c+m+1) 1)
  filter_upwards [eventually_ge_atTop (2^t)] with w hw
  let K := Nat.log 2 w
  let L := Nat.log 2 K+1
  have hl : 0 < L := Nat.succ_pos _
  have hk : (80000*(m+1)+c+m+1)*L < K := by
    simpa [K,L] using ht _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hw)
  have he : 80000*L ≤ K := by
    have hh := Nat.mul_le_mul_right L (by omega : 80000 ≤ 80000*(m+1)+c+m+1)
    omega
  have ha : c+(K+1)*m < (K-80000*L)*(m+1) := by
    have hh := Nat.le_mul_of_pos_right (c+m+1) hl
    have hv : c+(K+1)*m+80000*L*(m+1) < K*(m+1) := by nlinarith
    have hu : K*(m+1)=(K-80000*L)*(m+1)+80000*L*(m+1) :=
      by rw [←Nat.add_mul,Nat.sub_add_cancel he]
    omega
  calc
    _ ≤ 2^c*(2^(K+1))^m := Nat.mul_le_mul (Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le _)
    _ < (2^(K-80000*L))^(m+1) := by
      rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) ha

theorem scale_choice (m c : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∃ p i, (p=2 ∨ p=3) ∧ 2 < i ∧ p*i ≤ 2*w ∧
      c*w^m < Q p i^(m+1) := by
  let d := Q 2 2 + Q 3 2
  filter_upwards [scale_record,record_margin m (c+d^(m+1)),
    eventually_ge_atTop 1] with w hr hm hw
  unfold ScaleCap at hr
  push Not at hr
  obtain ⟨p,i,hp,hb,hi,hs,hq⟩ := hr
  have hp' : p=2 ∨ p=3 := by have := hp.two_le; omega
  have hh := hm.trans (Nat.pow_lt_pow_left hq (Nat.succ_ne_zero m))
  rw [Nat.add_mul] at hh
  refine ⟨p,i,hp',?_,hs,by omega⟩
  by_contra! he
  have hv : Q p i ≤ d := by
    rw [show i=2 by omega]
    unfold d
    rcases hp' with h|h <;> rw [h] <;> omega
  have hx := (Nat.pow_le_pow_left hv (m+1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hw : 0 < w^m))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.record_margin
#print axioms A211384Rounding.LastFall.scale_choice
