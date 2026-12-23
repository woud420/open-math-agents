import A211384Track22RecoverRadius

/-!
# A summable bound uniform in the larger odd prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 750000 in
theorem ratio_share (h : Prior n) (hn : w < n) (hk : 18 ≤ k)
    (hw : 2^(k-1) ≤ w.log2) (hi : 0 < i) (hu : 5*i ≤ w) (hr : r*i ≤ w) :
    (8*(2^k)^3*r^3)^2*a (2*i) ≤ a w := by
  have h₀ : 8*4416^3 ≤ 32*(2^k)^2 :=
    (by decide +kernel : 8*4416^3 ≤ 32*(2^18)^2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk) _))
  have h₁ : 8*(2^k)^3*4416^3 ≤ (2*2^k)^5 := by
    rw [Nat.mul_right_comm,Nat.mul_pow,show (2^k)^5=(2^k)^2*(2^k)^3 from Nat.pow_add _ 2 3,
      ←Nat.mul_assoc (2^5)]
    exact Nat.mul_le_mul_right _ h₀
  rcases le_total r (4416*(2*2^k)) with hb|hb
  · have ht := Nat.mul_le_mul_left (8*(2^k)^3) (Nat.pow_le_pow_left hb 3)
    rw [Nat.mul_pow 4416,←Nat.mul_assoc] at ht
    have hc := ht.trans (Nat.mul_le_mul_right _ h₁)
    rw [←Nat.pow_add,←Nat.pow_succ'] at hc
    have hs := Nat.pow_le_pow_left hc 2
    rw [←Nat.pow_mul (2^k.succ),←Nat.pow_mul 2 k.succ,show k.succ*((5+3)*2)=16*k+16 by omega] at hs
    exact (Nat.mul_le_mul_right _ hs).trans (radius_growth h hk hw hn hi hu)
  have hh := Nat.pow_le_pow_left hb 5
  rw [Nat.mul_pow 4416] at hh
  have hc := Nat.mul_le_mul_left (4416^5) h₁
  rw [←Nat.mul_assoc,Nat.mul_comm (4416^5),Nat.mul_assoc,←Nat.pow_add] at hc
  have hd := Nat.mul_le_mul_right (r^3) (hc.trans hh)
  rw [Nat.mul_right_comm,←Nat.pow_add] at hd
  have hg := gap_estimate h (by omega : 0 < 2*i) (by omega : 2*i ≤ w) hn
  have hs := Nat.mul_le_mul_left r (show 3*(2*i+1470) ≤ 4416*i by omega)
  rw [Nat.mul_left_comm r 4416] at hs
  have ht := hs.trans (Nat.mul_le_mul_left _ (hr.trans (Nat.le_add_right w 1470)))
  have he := Nat.mul_le_mul_left (r^16) hg
  rw [←Nat.mul_assoc (r^16) _ (a w),←Nat.mul_pow] at he
  have ha := he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 16))
  rw [Nat.mul_pow 4416,Nat.mul_assoc (4416^16),Nat.mul_left_comm (r^16),
    Nat.mul_left_comm (4416^16)] at ha
  have hh' := Nat.le_of_mul_le_mul_left ha (show 0 < (w+1470)^16 by positivity)
  have hx := Nat.pow_le_pow_left hd 2
  rw [Nat.mul_pow,←Nat.pow_mul 4416,←Nat.pow_mul r,Nat.mul_comm] at hx
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4416^16 by decide +kernel)
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ hx).trans hh'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ratio_share
