import A211384Track22FiniteEndThirdRoom

/-!
# The endpoint comparison for every positive cofactor
-/
namespace A211384Rounding

variable {p q x b c w : Nat}

/-- Except for row two, round the first row up to a multiple of two and the
second up to twice an odd number.  The product still lies below the endpoint. -/
theorem third_below (hp : 3≤p) (hq : p<q) (ho : ¬2∣q) :
    ∃ i j, 0 < i ∧ 0<j ∧ ¬2∣j ∧ p ≤ i*2 ∧ q≤j*2 ∧ i*(j*2)<p*q := by
  by_cases hi : q≤5
  · have he : q=5 := by omega
    subst q
    exact ⟨2,3,by decide,by decide,by decide,by omega,by decide,by omega⟩
  obtain ⟨j,hj,hj',h₁,h₂⟩ := offset_odd_ceil (by omega : 0<q) (by decide : 0<2)
  let i := (p+1)/2
  have hx : p ≤ i*2 ∧ i*2≤p+1 := by unfold i;omega
  have hr := Nat.mul_le_mul hx.2 (show j*2≤q+3 by omega)
  rw [Nat.mul_right_comm i, Nat.add_mul, Nat.mul_add p, Nat.one_mul] at hr
  have hh := Nat.mul_le_mul (by omega : 2≤p-1) (by omega : 4≤q-3)
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub] at hh
  exact ⟨i,j,by omega,hj,hj',hx.1,h₁,by omega⟩

theorem Prior.end_below (h : Prior (2*(p*(q*x))))
    (hp : 1<p) (hq : IsPrime q) (hl : p<q) (hx : 0<x) :
    a (p*x)*a (q*x)≤a (2*x)*a (p*(q*x)-1) := by
  have ha := lt_index hp (Nat.mul_pos (by omega : 0<q) hx)
  by_cases hi : p=2
  · exact Nat.mul_le_mul (term_mono (by rw [hi])) (term_mono (by omega))
  obtain ⟨i,j,hi',hj,ho,h₁,h₂,h₃⟩ := third_below (by omega) hl (odd_prime_not_even hq (by omega))
  have hv := Nat.mul_lt_mul_of_pos_right h₃ hx
  rw [Nat.mul_assoc i,Nat.mul_assoc j,Nat.mul_assoc p] at hv
  have ht := h.product hi' hj (by omega : 1<2*x) (.inr ho) (by omega)
  have hu := Nat.mul_le_mul_right x h₁
  have hk := Nat.mul_le_mul_right x h₂
  rw [Nat.mul_assoc] at hu hk
  rw [Nat.mul_comm (a (2*x))]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hu) (term_mono hk))
    (Nat.le_trans ht (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))

theorem EndCost.previous (he : EndCost p q x b) (h : Prior (2*(p*(q*x))))
    (hp : 1<p) (hq : IsPrime q) (hl : p<q) (hx : 0<x) :
    Q 2 (p*(q*x)-1)≤b*Q 2 x := by
  have hh := Nat.le_mul_of_pos_right q hx
  have hv := lt_index hp (by omega : 0<q*x)
  have hl := Nat.le_trans he (Nat.mul_le_mul_left _ (h.end_below hp hq hl hx))
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p*(q*x)-1))
  rw [Nat.mul_right_comm (Q ..),quot,Nat.mul_assoc b (Q ..),quot,Nat.mul_assoc b]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (term_mono (by omega))) hl

theorem EndCost.local_square (he : EndCost p q x b) (h : Prior (2*(p*(q*x))))
    (hp : IsPrime p) (hq : IsPrime q) (hl : p<q) (hx : 32≤x) (hu : 120≤q) :
    ∃ d, x≤2*d ∧ 2*d<2*(p*(q*x)) ∧ Q 2 d≤b^2 := by
  by_cases hi : p≤x
  · obtain ⟨d,hd,_,hn,hg⟩ := he.either_prime h hp hq hl hi hu
    exact ⟨d,hd,hn,hg⟩
  exact he.third_room_gain h hx (by omega) (odd_prime_not_even hp (by omega)) hl

theorem EndCost.swap (he : EndCost p q x b) : EndCost q p x b := by
  unfold EndCost
  rw [Nat.mul_left_comm q p,Nat.mul_comm (a (q*x))]
  exact he

/-- Two local lower bounds that each exclude a given endpoint cost. -/
def EndHigh (x y m c : Nat) :=
  c*Q 2 x<Q 2 (y-1) ∨
  (32≤x ∧ 120≤m ∧ ∀ d, x≤2*d → 2*d<2*y → c^2<Q 2 d)

theorem EndHigh.reject (hh : EndHigh x (p*(q*x)) (max p q) b)
    (h : Prior (2*(p*(q*x)))) (hp : IsPrime p) (hq : IsPrime q) (hl : p≠q)
    (hx : 0<x) : ¬EndCost p q x b := by
  suffices ∀ p q, EndHigh x (p*(q*x)) (max p q) b → Prior (2*(p*(q*x))) →
      IsPrime p → IsPrime q → p<q → ¬EndCost p q x b by
    rcases Nat.lt_or_gt_of_ne hl with hi|hi
    · exact this p q hh h hp hq hi
    rw [Nat.mul_left_comm p q,max_comm] at hh
    rw [Nat.mul_left_comm p q] at h
    exact fun he => this q p hh h hq hp hi he.swap
  intro p q hh h hp hq hi he
  rcases hh with hh|⟨hs,hu,hg⟩
  · exact Nat.not_lt_of_ge (he.previous h hp.large hq hi hx) hh
  rw [max_eq_right (Nat.le_of_lt hi)] at hu
  obtain ⟨d,hd,hn,hb⟩ := he.local_square h hp hq hi hs hu
  exact Nat.not_lt_of_ge hb (hg d hd hn)

theorem end_pair_all (b : Nat) :
    ∃ w, ∀ p q x, Prior (2*(p*(q*x))) → IsPrime p → IsPrime q → p≠q →
      0<x → EndCost p q x b → p*(q*x)<w := by
  obtain ⟨u,hu⟩ := doubling_bound (b^2)
  obtain ⟨v,hv⟩ := end_pair_uniform b
  obtain ⟨t,ht⟩ := doubling_bound (b*a (2*(2*u+32)))
  refine ⟨v+t+2,?_⟩
  suffices ∀ p q x, Prior (2*(p*(q*x))) → IsPrime p → IsPrime q → p<q →
      0<x → EndCost p q x b → p*(q*x)<v+t+2 by
    intro p q x h hp hq hl hx he
    rcases Nat.lt_or_gt_of_ne hl with hi|hi
    · exact this p q x h hp hq hi hx he
    rw [Nat.mul_left_comm p q] at h ⊢
    exact this q p x h hq hp hi hx he.swap
  intro p q x h hp hq hl hx he
  by_cases hi : p≤x
  · have := hv p q x h hp hq hl hi he
    omega
  have hh : x≤2*u+32 := by
    by_cases hs : 32≤x
    · obtain ⟨d,hd,hn,hg⟩ := he.third_room_gain h hs (by omega)
        (odd_prime_not_even hp (by omega)) hl
      have := hu _ d h hn hg
      omega
    omega
  have ha := Nat.le_mul_of_pos_right (Q 2 x) (positive hx)
  rw [quot] at ha
  have hd := Nat.le_trans (he.previous h hp.large hq hl hx) (Nat.mul_le_mul_left b
    (Nat.le_trans ha (term_mono (Nat.mul_le_mul_left 2 hh))))
  have hk := lt_index hp.large (Nat.mul_pos (by omega : 0<q) hx)
  have := ht _ _ h (by omega) hd
  omega

end A211384Rounding
#print axioms A211384Rounding.third_below
#print axioms A211384Rounding.Prior.end_below
#print axioms A211384Rounding.EndCost.previous
#print axioms A211384Rounding.EndCost.local_square
#print axioms A211384Rounding.EndCost.swap
#print axioms A211384Rounding.EndHigh.reject
#print axioms A211384Rounding.end_pair_all
