import A211384Track22FiniteTieFarShift

/-!
# Three odd deletions outside the first two odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_odd (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hf : 3≤r) (hi : r<s) (hj : s<u) (hv : 11≤u) (hy : 0<y)
    (hn : 5*(t*x)<n) (hl : 5*(t*x)<2*(r*(s*(u*y)))) (hd : 2*(r*(s*(u*y)))≤6*(t*x))
    (he : r≠3 ∨ s≠5) :
    Q 2 (s*(u*y))*Q 2 (r*(u*y))*Q 2 (r*(s*y))*(Q 2 (15*x)*(2*(r*(s*(u*y)))))≤
      a (5*(t*x)) := by
  by_cases ha : 120≤r
  · obtain ⟨j,k,m,h₁,h₂,h₃,h₄,h₅⟩ := tie_lane_full ha hi hj
    exact h.tie_fifteen_three_shift ht hx hf (by omega) (by omega) hy hn hl hd h₅
      h₁ h₂ h₄ (by omega)
  by_cases hb : 2*r≤s ∨ 11≤r
  · obtain ⟨k,m,hk⟩ := small_lane_odd hf hi hb hv
    have hx' : ∃ j, 0<j ∧ ¬2∣j ∧ 2*(j*r)≤k*s ∧ s≤80000*j := by
      by_cases hc : 2*r≤s
      · obtain ⟨j,h₁,h₂,h₃,h₄⟩ := tie_lane_first hf (by omega) hc
        exact ⟨j,h₁,h₂,Nat.le_trans h₄ (Nat.le_mul_of_pos_left _ hk.1),by omega⟩
      exact ⟨1,by decide,by decide,by rw [Nat.one_mul];exact hk.2.2.2.2.1,by omega⟩
    obtain ⟨j,h₁,h₂,h₃,h₄⟩ := hx'
    have hh := h.tie_fifteen_three_shift ht hx (by omega : 3≤u) hf (by omega : 1<s) hy hn
      (Nat.lt_of_lt_of_eq hl (by ac_rfl)) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hd)
      hk h₁ h₂ h₃ h₄
    simp only [Nat.mul_left_comm u s, Nat.mul_left_comm u r] at hh
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime hu (by omega)
  rcases (by
    have := odd_prime_not_even hr (by omega)
    have h₃ : r≠9 := by intro hh;subst r;have := hr.factors 3 (by decide);omega
    omega : (r=5 ∧ s=7) ∨ (r=7 ∧ 11≤s ∧ 13≤u)) with ⟨rfl,rfl⟩|⟨rfl,hs',hu'⟩
  · let j := (u-10)/20*2+1
    have hh : 0<j ∧ ¬2∣j ∧ 10*j≤u ∧ u≤30*j := by unfold j;omega
    have hw : SmallLane 7 5 u 1 3 := by unfold SmallLane;omega
    have ha' := h.tie_fifteen_three_shift ht hx (by decide : 3≤7) (by decide : 3≤5)
      (by omega : 1<u) hy hn (Nat.lt_of_lt_of_eq hl (by ac_rfl))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hd) hw hh.1 hh.2.1 (by omega) (by omega)
    rw [Nat.mul_left_comm 7 5] at ha'
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ha'
  obtain ⟨k,hk⟩ := small_lane_seven hs' hu'
  have hh := h.tie_fifteen_three_shift ht hx (by decide : 3≤7) (by omega : 3≤u)
    (by omega : 1<s) hy hn (Nat.lt_of_lt_of_eq hl (by ac_rfl))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hd) hk
    (by decide : 0<1) (by decide) (by rw [Nat.one_mul];exact hk.2.2.2.2.1) (by omega)
  simp only [Nat.mul_left_comm u s] at hh
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_odd
