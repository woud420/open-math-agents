import A211384Track22FourOddTiny

/-!
# Space left after transferring the terminal multiplier at the larger index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FoPlan.fit (hf : FoPlan p k m) (hd : 3*d≤2*t) (hq : 2*(p*y)≤t)
    (hz : z≤t+2*(2^k*(2*y))) (hfive : m=5 → z≤t+2^k*(2*y)) (hi : i*d≤m*z+2*d) :
    200*(2^(k+1)*((i+1)*d))≤199*(2*(p*t))+200*d := by
  by_cases hm : m=5
  · have hg := hf.five hm
    have hv := hfive hm
    subst m
    have h₁ := Nat.mul_le_mul_right y hg
    rw [Nat.mul_assoc] at h₁
    rw [Nat.mul_left_comm _ 2] at hv
    have h₂ : 8*((i+1)*d)≤61*t := by rw [Nat.add_mul,Nat.one_mul];omega
    have h₃ := Nat.mul_le_mul_left (2^k) h₂
    rw [Nat.mul_left_comm _ 8,Nat.mul_left_comm _ 61] at h₃
    have h₄ := Nat.mul_le_mul_right t hg
    rw [Nat.mul_assoc] at h₄
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  have h₁ := Nat.mul_le_mul_right y (hf.margin hm)
  rw [Nat.mul_assoc 5,Nat.mul_assoc 3,Nat.mul_assoc m] at h₁
  have h₂ := Nat.mul_le_mul_left m hz
  rw [Nat.mul_add,Nat.mul_left_comm (2^k) 2,Nat.mul_left_comm m 2,Nat.mul_left_comm m 2] at h₂
  have h₃ : 5*((i+1)*d)≤5*(m*t)+16*t := by
    rw [Nat.add_mul,Nat.one_mul];omega
  have h₄ := Nat.mul_le_mul_left (2^k) h₃
  rw [Nat.mul_add,Nat.mul_left_comm _ 5,Nat.mul_left_comm _ 5,Nat.mul_left_comm _ 16,←Nat.mul_assoc (2^k) m,
    Nat.mul_comm (2^k) m] at h₄
  have h₀ := Nat.mul_le_mul_right (2^k*t) hf.upper
  rw [←Nat.mul_assoc m] at h₀
  rcases hf.wide hm with ⟨he,hh⟩|hh
  · subst k
    rw [Nat.pow_zero,Nat.mul_one] at hh
    have h₅ := Nat.mul_le_mul_right t hh
    have h₆ := Nat.mul_le_mul_right t hf.upper
    rw [Nat.add_mul] at h₅
    rw [Nat.pow_one,Nat.add_mul,Nat.one_mul]
    rw [Nat.pow_zero,Nat.one_mul] at h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul_right t hh
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4] at h₅
  rw [Nat.pow_succ',Nat.mul_assoc]
  omega

theorem Prior.fo_transfer_end (h : Prior n) (hf : FoPlan p k m)
    (he : HighAt (2*t/3) d) (hq : 2*(p*y)≤t) (hy : 1<y) (ht : 1<t)
    (hn : 2*(p*t)<n) :
    ∃ w, t≤w ∧ 200*w≤199*(2*(p*t)) ∧ Q 2 d^(k+1)*Q m (2^k*(2*y))*a t≤a w := by
  have h₁ := he.large
  have h₂ := he.bound
  have h₃ := hf.lower
  have h₄ := Nat.le_mul_of_pos_left (2*y) (Nat.pow_pos (by decide : 0<2) (n:=k))
  have hv : ∃ j, 0<j ∧ (¬2∣m ∨ ¬2∣j) ∧ t≤j*(2^k*(2*y)) ∧
      j*(2^k*(2*y))≤t+2*(2^k*(2*y)) ∧ (m=5 → j*(2^k*(2*y))≤t+2^k*(2*y)) := by
    by_cases hm : m=5
    · obtain ⟨j,hj,h₅,h₆⟩ := ceil_mul (by omega : 0<2^k*(2*y)) (by omega : 0<t)
      exact ⟨j,hj,.inl (by omega),h₅,by omega,by omega⟩
    obtain ⟨j,hj,ho,h₅,h₆⟩ := odd_above (by omega : 0<2^k*(2*y)) (by omega : 0<t)
    exact ⟨j,hj,.inr ho,h₅,by omega,by omega⟩
  obtain ⟨j,hj,ho,h₅,h₆,h₀⟩ := hv
  let z := j*(2^k*(2*y))
  have hv := Nat.le_mul_of_pos_left z (by omega : 0<m)
  obtain ⟨i,hi,ho',h₇,h₈⟩ := odd_above (by omega : 0<d) (by unfold z at hv ⊢;omega : 0<m*z)
  let w := 2^(k+1)*((i+1)*d)-d
  have hh := hf.fit (by omega : 3*d≤2*t) hq (z:=z) (by unfold z;omega)
    h₀ (i:=i) (by omega)
  have h₉ := Nat.le_mul_of_pos_left ((i+1)*d) (Nat.pow_pos (by decide : 0<2) (n:=k+1))
  have ha : i*d≤w := by unfold w;rw [Nat.add_mul,Nat.one_mul] at h₉ ⊢;omega
  have hb : 200*w≤199*(2*(p*t)) := by unfold w;omega
  have hc : t≤z := h₅
  have hu := h.repeat_odd h₁ hi ho' (m:=k+1) (v:=w) (by unfold w;omega) (by omega)
  have hs := h.row (by omega : 0<m) hj (by omega : 1<2^k*(2*y)) ho
    (by change m*z<n;omega)
  have hh' := Nat.mul_le_mul hs (term_mono h₅)
  rw [quot] at hh'
  refine ⟨w,by omega,hb,?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hh' (term_mono h₇))) hu

end A211384Rounding
#print axioms A211384Rounding.FoPlan.fit
#print axioms A211384Rounding.Prior.fo_transfer_end
