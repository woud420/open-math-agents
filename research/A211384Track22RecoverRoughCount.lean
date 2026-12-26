import A211384Track22RecoverRoughPaid

/-!
# Many simultaneous falls with a small prime factor when no triple contributes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {h L : ℕ}

theorem FirstTie.paid_count (ht : FirstTie n z x y) (hl : 4*b ≤ 3*z)
    (hm : a (2*b) < 36*∑ i ∈ paidFalls z (2*b), (a i-a (i-1)))
    (he : ∀ i ∈ paidFalls z (2*b), ¬ShiftTriple i) :
    Q 2 b < 144*(paidFalls z (2*b)).card := by
  have hz := ht.after_two
  have hn := ht.floor
  have hc (i) (hi : i ∈ paidFalls z (2*b)) : a i-a (i-1) ≤ 4*a b := by
    have hx := (mem_paid.mp hi).left
    have hy := (mem_paid.mp hi).right
    have hh := ht.simple_modulus (by omega : 1 < i) (by omega) hy (he i hi)
    have := step_le (by omega : 3 ≤ i)
    omega
  have hh := hm.trans_le (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hc))
  rw [←quot 2 b,smul_eq_mul,Nat.mul_left_comm _ 4,←Nat.mul_assoc,←Nat.mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem FirstTie.paid_many (ht : FirstTie n z (2*z) (3*q)) (hw : RoughWindow z k L h)
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : (2*z+2)/3 ≤ b) (hl : 4*b ≤ 3*z)
    (he : ∀ i ∈ paidFalls z (2*b), ¬ShiftTriple i) :
    Q 2 b^2 < 5184*Q 2 z ∧ Q 2 b < 144*(paidFalls z (2*b)).card ∧
    2^(stepGain k L) < (144*(paidFalls z (2*b)).card)^(13*h+1) ∧
    ∀ i ∈ paidFalls z (2*b), ∃ r s, r.Prime ∧ s.Prime ∧ r < s ∧ i=r*s ∧
      r < 3*2^(14*h) ∧ Q r (s-1) < Q r s ∧ Q 2 b ≤ 72*Q 2 i ∧
      Q 2 b*Q 2 i < 72*Q 2 z := by
  have hn := ht.floor
  have hv := ht.jump_rest hp hz hu hd (by omega : 2*((2*z+2)/3) ≤ 2*b) (by omega)
  have hm := paid_mass (by omega) (by omega) hv
  have hc := ht.paid_count hl hm he
  have hg : 3*2^stepCut k L h ≤ b := by
    have hh := hw.fits
    have hh' := hw.toStepWindow.depth
    have hd' : 2 ≤ 2^(14*h) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 1 ≤ 14*h)
    have := Nat.mul_le_mul_left (3*2^stepCut k L h) hd'
    omega
  have hf := ht.smooth_lower hw.toStepWindow hg (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (paidFalls z (2*b)).card by omega)
  refine ⟨ht.paid_square (mem_paid.mp hj) hp (by omega) hu hd hb hl (he j hj),
    hc,hf.trans_le (Nat.pow_le_pow_left hc.le _),?_⟩
  intro i hi
  have hh := mem_paid.mp hi
  obtain ⟨r,s,hr,hs,ha,hg',hw'⟩ := hh.primes (by omega) (he i hi)
  exact ⟨r,s,hr,hs,ha,hg',hh.small ht hw (by omega) hr hs hg' ha.le,hw',
    hh.ratio ht hl (he i hi),ht.paid_return hh hp (by omega) hu hd hb le_rfl (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.paid_count
#print axioms A211384Rounding.LastFall.FirstTie.paid_many
