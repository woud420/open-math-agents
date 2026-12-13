import A211384BridgeEarly
import A211384SixthRatio

/-!
# Divisors shared between a prime-square predecessor and another base

If T divides a(p²−1) as well as a(q)a(q−1), the near-squarefreeness
at q and the sixth powers at p constrain T outside a(p−1).
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 1800000

private theorem transfer {T Y B f : ℕ} (ht : 0<T) (hy : 0<Y)
    (hd : T ∣ Y^2*(B*f^6)) :
    ∃ u : ℕ, 0<u ∧ u^2 ∣ T ∧ T ∣ u^2*(T.gcd Y*(B*f)) := by
  obtain ⟨s,u,hs,hu,h₁,h₂⟩ := Nat.sq_mul_squarefree_of_pos ht
  have h₃ : s ∣ T := by rw [←h₁]; exact dvd_mul_left ..
  have h₄ : s ∣ Y*(B*f) := by
    apply (h₂.dvd_pow_iff_dvd (by decide : 6≠0)).mp
    rw [mul_pow,mul_pow]
    exact (h₃.trans hd).trans (Nat.mul_dvd_mul (pow_dvd_pow _ (by decide : 2≤6))
      (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 6≠0)) dvd_rfl))
  have h₆ : s/s.gcd Y ∣ B*f :=
    (Nat.coprime_div_gcd_of_squarefree h₂ hy.ne').dvd_of_dvd_mul_left
      ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans h₄)
  have h₇ : s.gcd Y ∣ T.gcd Y :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₃) (Nat.gcd_dvd_right ..)
  refine ⟨u,hu,by rw [←h₁]; exact dvd_mul_right ..,?_⟩
  have h₈ := Nat.mul_dvd_mul h₇ h₆
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h₈
  have h₉ := Nat.mul_dvd_mul (dvd_refl (u^2)) h₈
  rwa [h₁] at h₉

theorem sixth_clear {X H D A B c f : ℕ} (p : Twisted H X D A B c f) :
    (X-1)*(X*H+1) ∣ (X-1)^2*(B*f^6) := by
  have hx := p.pos.1
  let V := X*H+1
  have hd : V ∣ (H+1)*(B*f^6) := by rw [←p.hv]; exact dvd_mul_left ..
  have hd' : V ∣ (X-1)*(B*f^6) := by
    have h₁ : V ∣ X*((H+1)*(B*f^6)) := dvd_mul_of_dvd_right hd _
    have h₂ : V ∣ V*(B*f^6) := dvd_mul_right ..
    rw [show (X-1)*(B*f^6)= X*((H+1)*(B*f^6))-V*(B*f^6) by
      unfold V
      apply Nat.eq_sub_of_add_eq
      linarith only [congrArg (·*(B*f^6)) (Nat.sub_add_cancel (by omega : 1≤X))]]
    exact Nat.dvd_sub h₁ h₂
  rw [sq,mul_assoc]
  exact Nat.mul_dvd_mul dvd_rfl hd'

theorem sixth_scale {X H D A B c f : ℕ} (p : Twisted H X D A B c f)
    (hl : 200*L 2 ≤ L H) (hx : 999*L H < 334*L X) :
    40*L (B*f)<7*L X := by
  obtain ⟨hX,ha,hb,_,hf⟩ := p.pos
  have h₁ := lmono (Nat.mul_pos hb (pow_pos hf 6)) p.heights.2.2.2
  rw [lmul hb (pow_pos hf 6),lpow,
    lmul (by decide) (Nat.mul_pos p.hd (Nat.lt_trans Nat.zero_lt_one hX)),
    lmul p.hd (Nat.lt_trans Nat.zero_lt_one hX)] at h₁
  have h₂ := lmono (pow_pos hb 100)
    ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left B ha) 100).trans p.hs)
  rw [lpow] at h₂
  rw [lmul hb hf]
  norm_num at h₁ h₂
  linarith only [hl,hx,h₁,h₂,p.growth.2.2,lpos p.hh]

theorem Early.shared {p q H J T : ℕ} (hp : Early p H) (hq : Early q J)
    (hb : a (p^2-1)=(a p-1)*(a p*H+1))
    (ht : 0<T) (hd : T ∣ a (p^2-1)) (hd' : T ∣ a q*a (q-1)) :
    1000*L T < 1000*L (T.gcd (a p-1)) + 175*L (a p) + 4*L (a q) := by
  obtain ⟨D,A,B,c,f,h⟩ := hp.twist
  have h₀ := h.pos.1
  rw [hb] at hd
  obtain ⟨u,hu,h₁,h₂⟩ := transfer ht (show 0<a p-1 by omega) (hd.trans (sixth_clear h))
  have h₃ := hq.squares u 1 (h₁.trans hd') (by simp)
  rw [mul_one] at h₃
  have h₄ := lmono (pow_pos hu 200) h₃.le
  rw [lpow] at h₄
  norm_num at h₄
  have hg := Nat.gcd_pos_of_pos_left (a p-1) ht
  obtain ⟨_,_,hB,_,hf⟩ := h.pos
  have h₅ := lmono ht (Nat.le_of_dvd (Nat.mul_pos (pow_pos hu 2)
    (Nat.mul_pos hg (Nat.mul_pos hB hf))) h₂)
  rw [lmul (pow_pos hu 2) (Nat.mul_pos hg (Nat.mul_pos hB hf)),lpow,
    lmul hg (Nat.mul_pos hB hf)] at h₅
  norm_num at h₅
  linarith only [h₄,h₅,sixth_scale h hp.large hp.upper,hq.upper,
    lpos (show 1<a q from by obtain ⟨_,_,_,_,_,s⟩ := hq.twist; exact s.pos.1)]

end A211384Bridge
