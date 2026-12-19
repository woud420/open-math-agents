import A211384Track22OffsetLMersenneClash

/-!
# The power of two dividing any low index is uniformly bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mersenne_bound (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n k, OddBand n b (2^k-1) → k<w := by
  obtain ⟨u,hu⟩ := hg.mersenne_prime b
  obtain ⟨v,hv⟩ := hg.mersenne_clash b
  refine ⟨u+v,?_⟩
  intro n k h
  by_cases ht : u≤k
  · have := hv n k h (hu n k h ht).1
    omega
  omega

theorem AboveTwo.two_part_bound (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n k d, Prior n → ¬2∣d → 2*(d*2^k)<n → Q 2 (d*2^k)≤b → k<w := by
  obtain ⟨u,hu⟩ := hg.mersenne_bound b
  obtain ⟨v,hv⟩ := hg.low_previous b
  refine ⟨u+v+4,?_⟩
  intro n k d h ho hn hc
  apply Nat.lt_of_not_ge
  intro hk
  have hi := Nat.lt_two_pow_self (n:=k)
  have hh := Nat.le_mul_of_pos_left (2^k) (by omega : 0<d)
  have hd := Nat.pow_dvd_pow 2 (by omega : 1≤k)
  rw [Nat.pow_one] at hd
  have hl := Nat.le_trans (h.scale twoPrime (by omega) (by omega) (.inr ho) hn) hc
  have hb := hv n _ h (by omega) (by omega) hl (two_power_not_three k)
  have hs : OddBand n b (2^k-1) := ⟨h,⟨by omega,by omega,hb⟩,by omega⟩
  have := hu n k hs
  omega

theorem AboveTwo.two_power_bound (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x k, Prior n → 0<x → 2*x<n → Q 2 x≤b → 2^k∣x → k<w := by
  obtain ⟨w,hw⟩ := hg.two_part_bound b
  refine ⟨w,?_⟩
  intro n x k h hx hn hc hd
  obtain ⟨i,d,he,ho⟩ := strip_power hx twoPrime
  rw [Nat.mul_comm] at he
  rw [he] at hn hc
  have hh := hw n i d h ho hn hc
  apply Nat.lt_of_le_of_lt _ hh
  apply Nat.le_of_not_lt
  intro hi
  have ha := Nat.dvd_trans (Nat.pow_dvd_pow 2 hi) hd
  rw [Nat.pow_succ,he,Nat.mul_comm d] at ha
  obtain ⟨u,hu⟩ := ha
  rw [Nat.mul_assoc] at hu
  exact ho ⟨_,Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<2)) hu⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mersenne_bound
#print axioms A211384Rounding.AboveTwo.two_part_bound
#print axioms A211384Rounding.AboveTwo.two_power_bound
