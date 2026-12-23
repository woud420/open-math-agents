import A211384Track22RecoverPeakRatio

/-!
# A doubling record transferable to every interval of ratio five halves
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem radius_record (hk : 18 ≤ k) :
    (16*k+16)*(20*k+1) + (44*k+6) ≤ 2^(k-1) := by
  induction k,hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [show k+1-1=k-1+1 by omega,Nat.pow_succ]
    have h₂ := Nat.mul_le_mul_left (16*k+16) (show 360 ≤ 20*k+1 by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at ih h₂ ⊢
    omega

theorem radius_witness (hk : 18 ≤ k) (hw : 2^(k-1) ≤ w.log2) :
    ∃ d, 1 < d ∧ 32*d ≤ w ∧ 2^(16*k+16) ≤ Q 2 d := by
  let j := (16*k+16)*(20*k+1)+24*k
  have hh : j+20*k+6 ≤ 2^(k-1) := by unfold j; have := radius_record hk;omega
  obtain ⟨d,hd,ht,hg⟩ := dilation_record (by omega : 10 ≤ k)
    (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 1);omega : j < 2^k)
    (by unfold j;omega)
  have hi : w ≠ 0 := by
    rintro rfl
    change 2^(k-1) ≤ 0 at hw
    have := Nat.pow_pos (n:=k-1) (by decide : 0 < 2)
    omega
  refine ⟨d,hd,?_,?_⟩
  · apply (Nat.mul_le_mul_left 32 ht).trans
    rw [show 32=2^5 by decide,←Nat.pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5+(j+20*k+1) ≤ w.log2)).trans
      ((Nat.le_log2 hi).mp le_rfl)
  unfold j at hg
  rw [Nat.add_sub_cancel,Nat.pow_mul] at hg
  exact Nat.le_of_not_lt fun he => hg.not_ge (Nat.pow_le_pow_left he.le _)

theorem radius_growth (h : Prior n) (hk : 18 ≤ k) (hw : 2^(k-1) ≤ w.log2)
    (hn : w < n) (hi : 0 < i) (ht : 5*i ≤ w) :
    2^(16*k+16) * a (2*i) ≤ a w := by
  obtain ⟨d,hd,hl,hb⟩ := radius_witness hk hw
  obtain ⟨u,hu,ho,ha,hc⟩ := odd_above (by omega : 0 < d) (by omega : 0 < 2*i)
  have hg := h.row (by decide : 0 < 2) hu hd (.inr ho) (by omega)
  have he := Nat.mul_le_mul (hb.trans hg) (term_mono ha)
  rw [quot] at he
  exact he.trans (term_mono (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.radius_record
#print axioms A211384Rounding.LastFall.radius_witness
#print axioms A211384Rounding.LastFall.radius_growth
