import A211384Track22FiniteSpanDoubleCost

/-!
# Two doubled deletion terms in a single interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_double_narrow (hp : IsPrime p) (hr : IsPrime r) (ht : IsPrime t)
    (hl : 3≤p) (hb : p<11) (hi : p<r) (hj : p+6≤t) (hk : 11≤t) (hf : p=5 → 13≤t) (hg : p=7 → 17≤t) :
    2*(p*r)≤(r-1)*t ∧ 2*p<t := by
  have hv := odd_prime_not_even hr (by omega)
  have hw := lane_small_prime ht (by omega)
  have hu : p=3 ∨ p=5 ∨ p=7 := by
    by_cases hp' : p=3
    · exact .inl hp'
    have := lane_small_prime hp (by omega)
    omega
  rcases hu with rfl|rfl|rfl
  · have hh := Nat.mul_le_mul_left (r-1) hk
    rw [Nat.mul_comm _ 11] at hh
    omega
  · have hh := Nat.mul_le_mul_left (r-1) (by omega : 11≤t)
    rw [Nat.mul_comm _ 11] at hh
    by_cases hi' : r≤9
    · have := lane_small_prime hr (by omega)
      have ht' : 13≤t := by
        exact hf rfl
      have hh' := Nat.mul_le_mul_left (r-1) ht'
      rw [Nat.mul_comm _ 13] at hh'
      omega
    omega
  have := lane_small_prime hr (by omega)
  have hh := Nat.mul_le_mul_left (r-1) (by omega : 17≤t)
  rw [Nat.mul_comm _ 17] at hh
  omega

theorem span_double_wide (hp : 11≤p) (hr : p<r) (ht : p+4≤t) :
    ∃ k, 0<k ∧ ¬2∣k ∧ k≤p ∧ p≤2*k ∧ 2*k<t ∧ p*r≤(r-1)*t := by
  refine ⟨2*((p+1)/4)+1,by omega,by omega,by omega,by omega,by omega,?_⟩
  have hu := Nat.mul_le_mul_left (r-1) (by omega : p+1≤t)
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.mul_comm r p] at hu
  omega

theorem Prior.span_double_pair (h : Prior n) (hl : 3≤p) (hx : 0<x)
    (hi : p<r) (hj : r<t) (ho : ¬2∣r) (hk : 0<k) (hk' : ¬2∣k)
    (hv : k≤p) (ht : 2*k<t) (hb : p≤k*m) (hc : 2*(p*r)≤m*((r-1)*t))
    (hd : d=p*(r*(t*x))) (hn : d≤n) :
    a (2*(p*(t*x)))*a (2*(p*(r*x))) ≤ a (d-1)*a (m*(2*(t*x))) := by
  let f := (r-1)/2
  have hf : 0<f ∧ 2*f+1=r := by unfold f;omega
  have hr := Nat.mul_pos (by omega : 0<r) hx
  have ht' := Nat.mul_pos (by omega : 0<t) hx
  have hu := Nat.le_mul_of_pos_right p ht'
  have h₀ := Nat.mul_pos (by omega : 0<p) hr
  have h₁ : 2*(p*(t*x)) ≤ k*(m*(2*(t*x))) := by
    rw [←Nat.mul_assoc k m,Nat.mul_left_comm _ 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  have h₂ : 2*(p*(r*x)) ≤ f*(m*(2*(t*x))) := by
    rw [Nat.mul_left_comm m 2,←Nat.mul_assoc f 2,Nat.mul_comm f 2,
      show 2*f=r-1 by omega,Nat.mul_left_comm _ m]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right x hc
  have h₃ : f*(2*(p*(t*x)))+k*f≤d := by
    rw [Nat.mul_left_comm f 2,←Nat.mul_assoc 2 f,hd,Nat.mul_left_comm p r,
      ←hf.2,Nat.succ_mul (2*f)]
    exact Nat.add_le_add_left (Nat.mul_le_mul hv
      (Nat.le_trans (by omega : f≤t) (Nat.le_mul_of_pos_right _ hx))) _
  have h₄ : k*(2*(p*(r*x)))+k*f≤d := by
    rw [Nat.mul_left_comm k 2,←Nat.mul_assoc 2 k,hd,Nat.mul_left_comm r t,Nat.mul_left_comm p t]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ht)
    rw [Nat.succ_mul (2*k)]
    exact Nat.add_le_add_left (Nat.mul_le_mul hv
      (Nat.le_trans (by omega : f≤r) (Nat.le_mul_of_pos_right _ hx))) _
  exact h.span_cover hk hf.1 (.inl hk') (by omega) (by omega) h₁ h₂ h₃ h₄ hn

end A211384Rounding
#print axioms A211384Rounding.span_double_narrow
#print axioms A211384Rounding.span_double_wide
#print axioms A211384Rounding.Prior.span_double_pair
