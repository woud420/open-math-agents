import A211384Track22FiniteTenthsSteps

/-!
# Uniform polynomial payments throughout a bounded ratio of indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ThirdPay.weaken (h : ThirdPay n d b) (hc : c≤b) : ThirdPay n d c :=
  ⟨h.1.weaken hc,fun v y hy hv hn=>Nat.le_trans (Nat.mul_le_mul_right _ hc) (h.2 v y hy hv hn)⟩

def ThirdRange (n d b k : Nat) :=
  ∀ j, d≤k*j → j≤d → ThirdPay n j b

theorem ThirdRange.weaken (h : ThirdRange n d b k) (hc : c≤b) (hm : m≤k) :
    ThirdRange n d c m :=
  fun j hj hj'=> (h j (Nat.le_trans hj (Nat.mul_le_mul_right _ hm)) hj').weaken hc

theorem ThirdRange.step (h : ThirdRange n d b (k*m)) (hi : d≤k*i) (hl : i≤d) :
    ThirdRange n i b m := by
  intro j hj hj'
  exact h j (Nat.le_trans hi (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hj))
    (Nat.le_trans hj' hl)

theorem ThirdRange.self (h : ThirdRange n d b k) (hk : 0<k) : ThirdPay n d b :=
  h d (Nat.le_mul_of_pos_left _ hk) (Nat.le_refl _)

theorem third_range_uniform (b k m : Nat) :
    ∃ w, ∀ n d, Prior n → w≤d → ThirdRange n d (b*d^k) m := by
  obtain ⟨w,hw⟩ := third_pay_uniform (b*m^k) k
  refine ⟨m*w+1,?_⟩
  intro n d h hd j hj _
  have hh := Nat.lt_of_mul_lt_mul_left (by omega : m*w<m*j)
  apply (hw n j h (Nat.le_of_lt hh)).weaken
  have ha := Nat.pow_le_pow_left hj k
  rw [Nat.mul_pow] at ha
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ha

theorem ThirdPay.lower (h : ThirdPay n d b) (hi : 2≤ i) (hd : d≤14*i) (hn : i<n) :
    b≤a i := by
  have hp := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 4≤2*i) (by omega : 4≤2*i))
    (by omega : i≤2*i)
  apply h.1.1 _ _ hn
  rw [Nat.pow_succ,Nat.pow_two]
  omega

def FourWindow (n d b k : Nat) :=
  ∃ j u v, d≤k*j ∧ j≤d ∧ j≤3*u ∧ 7*j≤10*v ∧ (j≤2*u ∨ 5*j≤6*v) ∧
    u<n ∧ v<n ∧ SmallFour j ∧ a u*a v<b*modulus j

theorem FourWindow.step (h : FourWindow n i b m) (hi : d≤k*i) (hl : i≤d) (hc : b≤c) :
    FourWindow n d c (k*m) := by
  obtain ⟨j,u,v,hj,hj',hd,he,ha,hb,hh,hf,hu⟩ := h
  exact ⟨j,u,v,Nat.le_trans hi (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hj),
    Nat.le_trans hj' hl,hd,he,ha,hb,hh,hf,Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ hc)⟩

end A211384Rounding
#print axioms A211384Rounding.ThirdPay.weaken
#print axioms A211384Rounding.ThirdRange.weaken
#print axioms A211384Rounding.ThirdRange.step
#print axioms A211384Rounding.ThirdRange.self
#print axioms A211384Rounding.third_range_uniform
#print axioms A211384Rounding.ThirdPay.lower
#print axioms A211384Rounding.FourWindow.step
