import A211384Track22OriginEqual
import A211384Track22InterpSplitLow

/-!
# Chaining three doubling quotients below an endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_join (h : Prior n) (hp : 0<p) (hi : 1 < i) (hj : 0<j)
    (ho : ¬2∣p ∨ ¬2∣j) (hl : x ≤ j*i) (hu : p*(j*i)≤y) (hn : y<n) :
    Q p i*a x≤a y :=
  Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hl))
    (Nat.le_trans (h.interp_move hp hi hj ho (Nat.lt_of_le_of_lt hu hn)) (term_mono hu))

theorem Prior.origin_pair_even (h : Prior n) (hi : 1 < i) (hj : i ≤ j)
    (hx : 3*x≤j) (hu : 6*j≤y) (hn : y<n) : Q 2 j*Q 2 i*a (x)≤a y := by
  obtain ⟨c,hc,ho,h₁,h₂⟩ : ∃ c, 0<c ∧ ¬2∣c ∧ x≤c*i ∧ c*i ≤ j := by
    by_cases he : x ≤ i
    · exact ⟨1,by decide,by decide,by omega,by omega⟩
    obtain ⟨c,hc,ho,h₁,h₂⟩ := interp_odd_near (by omega : 0 < i) (by omega : 0<x)
    exact ⟨c,hc,ho,h₁,by omega⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.origin_join (by decide : 0<2) hi hc (.inr ho)
    h₁ (by omega : 2*(c*i)≤3*j) (by omega))) (h.origin_join (by decide : 0<2)
    (by omega : 1<j) (by decide : 0<3) (.inr (by decide)) (Nat.le_refl _) (by omega) hn)

theorem Prior.origin_three_even (h : Prior n) (hi : 1 < i) (hj : i ≤ j) (hk : j≤k)
    (hx : 3*x≤j) (hu : 10*k≤y) (hl : 6*j≤5*k ∨ 14*k≤y) (hn : y<n) :
    Q 2 k*(Q 2 j*Q 2 i)*a (x)≤a y := by
  obtain ⟨c,hc,ho,h₁,h₂⟩ : ∃ c, 0<c ∧ ¬2∣c ∧ 6*j≤c*k ∧ 2*(c*k)≤y := by
    rcases hl with hl|hl
    · exact ⟨5,by decide,by decide,hl,by omega⟩
    exact ⟨7,by decide,by decide,by omega,by omega⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.origin_pair_even hi hj hx h₁ (by omega)))
    (h.origin_join (by decide : 0<2) (by omega : 1<k) hc (.inr ho) (Nat.le_refl _) h₂ hn)

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_join
#print axioms A211384Rounding.Prior.origin_pair_even
#print axioms A211384Rounding.Prior.origin_three_even
