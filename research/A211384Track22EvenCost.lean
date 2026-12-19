import A211384Track22FiveCost

/-!
# Even indices with a third prime divisor forced by quotient bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.seven_cost (h : Prior n) (hx : 20≤x) (hq : 7≤q)
    (ho : ¬2∣q) (hy : 4*(q*x)<n)
    (hc : a (4*(q*x))*a x≤d*(a (2*x)*a (q*x))) :
    ∃ t, q*x≤3*t ∧ 25*t≤12*((q-2)*x) ∧ a ((q-2)*x)≤d*d*a t := by
  let t := (q*x+2)/3
  have he := Nat.mul_le_mul_right x hq
  have hl : q*x≤3*t ∧ 3*t≤q*x+2 := by unfold t;omega
  have hm : (q-2)*x=q*x-2*x := Nat.sub_mul ..
  refine ⟨t,hl.1,by omega,?_⟩
  exact h.from_third (by omega) hy (by omega) (by omega) hl.2 hl.1 hc
    (by omega) (by omega) (by omega)

theorem AboveTwo.even_cost (hg : AboveTwo) (d : Nat) :
    ∃ w, ∀ n x q, Prior n → 0<x → 3≤q → ¬2∣q → 4*(q*x)<n →
      a (4*(q*x))*a x≤d*(a (2*x)*a (q*x)) → 2*(q*x)<w := by
  obtain ⟨u,hu⟩ := hg (d*d) 25 12 (by decide) (by decide)
  obtain ⟨v,hv⟩ := hg.triples.index (d*a (2*20))
  refine ⟨12*u+2*v+1,?_⟩
  intro n x q h hx hq ho hy hc
  have hq' := Nat.mul_le_mul_right x hq
  by_cases he : x≤20
  · have hi := Nat.le_mul_of_pos_right (a (4*(q*x))) (positive hx)
    have hh := Nat.le_trans (term_mono (by omega : 3*(q*x)≤4*(q*x))) (Nat.le_trans hi hc)
    have ht := Nat.le_trans hh (Nat.mul_le_mul_left d
      (Nat.mul_le_mul_right _ (term_mono (by omega : 2*x≤2*20))))
    rw [←Nat.mul_assoc d] at ht
    have hm : q*x<v := Nat.lt_of_not_ge fun hz => Nat.not_le_of_lt (hv _ hz) ht
    omega
  by_cases hh : q=3
  · subst q
    have hm := h.three_cost (by omega) hy hc
    have : 2*x<u := Nat.lt_of_not_ge fun ht =>
      Nat.not_le_of_lt (hu _ (5*x) ht (by omega)) hm
    omega
  by_cases hh' : q=5
  · subst q
    obtain ⟨i,hi,hm⟩ := h.five_cost (by omega) hy hc
    have : 2*x<u := Nat.lt_of_not_ge fun ht =>
      Nat.not_le_of_lt (hu _ (5*i) ht (by omega)) hm
    omega
  obtain ⟨t,ht,hi,hm⟩ := h.seven_cost (by omega) (by omega) ho hy hc
  have : t<u := Nat.lt_of_not_ge fun hz => Nat.not_le_of_lt (hu _ _ hz hi) hm
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_cost
#print axioms A211384Rounding.AboveTwo.even_cost
