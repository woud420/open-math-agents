import A211384Track22OffsetLSixPack

/-!
# Tripling quotients at the terminal deletion for every least prime above seventy
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat}

theorem Prior.junction_pack (h : Prior n) (hp : 73≤p) (ht : 10000≤A)
    (hn : 2*(p*A)<n) (hc : Q 2 A≤b) (hf : Q 2 (p*A)≤b) (hj : 4*3^j<p) :
    Q 3 ((A+2)/3)^(j+2) ≤ b^3*Q p A := by
  let v := (A+2)/3
  have hv : A≤3*v ∧ 3*v≤A+2 := by unfold v;omega
  have h₁ := Nat.mul_le_mul_right A hp
  have h₂ := Nat.mul_le_mul_right (a (p*A)) hf
  rw [quot] at h₂
  have h₃ : 0<b := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<A))
  rw [Nat.mul_assoc,quot]
  by_cases h₄ : j<3
  · have h₅ := Nat.pow_le_pow_of_le (by decide : 1<3) (by omega : j+2≤4)
    have h₆ := Nat.mul_le_mul_right (3*v) h₅
    have h₇ := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<v)
      (by decide : 0<3) (m:=j+2) (by omega)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hv.1))
    exact Nat.le_trans h₇ (Nat.le_trans (term_mono (by omega))
      (Nat.le_trans h₂ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))))
  let k := j-3
  have hk : j=k+3 := by unfold k;omega
  have hl : 3^k*(318*v)≤2*(p*A) := by
    have hi := Nat.mul_le_mul_right A (Nat.le_of_lt hj)
    rw [hk,Nat.pow_add,Nat.mul_comm (3^k),←Nat.mul_assoc 4,Nat.mul_assoc] at hi
    have hq := Nat.mul_le_mul_left (3^k) (by omega : 318*v≤216*A)
    rw [Nat.mul_left_comm _ 216] at hq
    omega
  have h₅ := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<v)
    (by decide : 0<318) (m:=k) (by omega)
  have h₆ := h.off_six_pack ht (by omega) hc
  rw [show j+2=k+5 by omega,Nat.pow_add,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₆)
  rw [Nat.mul_left_comm,Nat.pow_succ b 2,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 106*A≤318*v)))
  exact Nat.le_trans h₅ (Nat.le_trans (term_mono hl) h₂)

end A211384Rounding
#print axioms A211384Rounding.Prior.junction_pack
