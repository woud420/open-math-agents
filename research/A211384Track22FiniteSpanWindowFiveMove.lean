import A211384Track22FiniteSpanWindowFiveDouble

/-!
# Moving pairs of quadrupled indices into the remaining range
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j : Nat}

def SpanFirstFour (x : Nat) :=
  ∃ t, Factor x t ∧ 105∣x ∧ (t=11 ∨ t=13 ∨ t=17 ∨ t=19)

theorem Prior.span_window_three_move (h : Prior n) (hn : 2*x≤n)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hp : IsPrime p) (hr : IsPrime r)
    (hs : IsPrime s) (h₁ : 2<p) (h₂ : p<r) (h₃ : r<s)
    (hi' : 5≤ i) (hj' : 5≤j) (hk' : 0<k) :
    a (4*i)*a (4*j)*a (4*k)≤a (2*x-1)^2*a i := by
  have hh := Nat.mul_le_mul_right i (by omega : 3≤p)
  have hh' := Nat.mul_le_mul_right j (by omega : 4≤r)
  have h₄ := lane_small_prime hr (by omega)
  have h₅ := lane_small_prime hs (by omega)
  rw [Nat.pow_two]
  by_cases he : 5≤p
  · have ht := h.four_pair hn hi hk hp he (by omega) (by omega) hi' hk'
    rw [Nat.mul_right_comm,Nat.mul_right_comm (a (2*x-1))]
    exact Nat.mul_le_mul ht (term_mono (by omega))
  obtain rfl : p=3 := by have := odd_prime_not_even hp (by omega);omega
  by_cases he' : 11≤s
  · have ht := h.four_pair hn hj hk hr (by omega) he' h₃ hj' hk'
    have hv := span_room_le (by decide : 0<3) hi hj (by omega : 1*3≤1*r)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul (term_mono (by omega)) (Nat.le_trans ht
      (Nat.mul_le_mul_left _ (term_mono (by omega))))
  obtain ⟨rfl,rfl⟩ : r=5 ∧ s=7 := by omega
  have hv := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<2*k) (.inr (by decide)) (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (a (4*j))]
  exact Nat.mul_le_mul (term_mono (by omega)) (Nat.le_trans
    (Nat.mul_le_mul (term_mono (by omega : 4*k≤2*(2*k)))
      (term_mono (by omega : 4*j≤3*(2*k))))
    (Nat.le_trans hv (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

theorem Prior.span_window_four_move (h : Prior n) (hn : 2*x≤n)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hp : IsPrime p)
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (h₁ : 2<p) (h₂ : p<r) (h₃ : r<s) (h₄ : s<t)
    (hi' : 5≤ i) (hj' : 5≤j) (hk' : 0<k) (hm' : 0<m)
    (hf : ¬SpanFirstFour x) :
    a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)) ≤ a (2*x-1)^3*(a i*a j) := by
  have h₅ := lane_small_prime hr (by omega)
  have h₆ := lane_small_prime hs (by omega)
  have h₇ := lane_small_prime ht (by omega)
  have h₈ := Nat.mul_le_mul_right i (by omega : 3≤p)
  by_cases he : 5≤p
  · have hv := h.four_limit hn hi hj hk hm hp hr he h₂ h₃ h₄ (by omega) hi' hj' hk' hm'
    rw [Nat.pow_succ',Nat.mul_assoc (a (2*x-1))]
    unfold FourLimit at hv
    exact Nat.mul_le_mul (term_mono (by omega)) hv
  obtain rfl : p=3 := by have := odd_prime_not_even hp (by omega);omega
  apply h.four_three hn hi hj hk hm hr hs (by omega) h₃ h₄ _ hj' hk' hm'
  intro h₉
  obtain ⟨rfl,rfl⟩ : r=5 ∧ s=7 := by omega
  have h₀ := Factor.triple (show Factor x 3 from ⟨hp,i,hi⟩)
    (show Factor x 5 from ⟨hr,j,hj⟩) (show Factor x 7 from ⟨hs,k,hk⟩) h₂ h₃
  by_contra! he'
  exact hf ⟨t,⟨ht,m,hm⟩,h₀,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_window_three_move
#print axioms A211384Rounding.Prior.span_window_four_move
