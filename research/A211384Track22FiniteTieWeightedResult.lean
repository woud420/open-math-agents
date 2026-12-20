import A211384Track22FiniteTieWeightedDown

/-!
# An index with four odd factors for every sufficiently large third prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieOddWitness (t x : Nat) :=
  (∃ d, 5*(t*x)<d ∧ d≤6*(t*x) ∧ SpanOdd d ∧
      a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d) ∨
    (∃ y j, 5*(t*x)<210*y ∧ 210*y≤6*(t*x) ∧ OddSupport 3 5 7 y ∧
      a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*(210*y)*modulus (210*y) ∧
      35*y<j ∧ j≤42*y ∧ SpanOdd j ∧
      a (21*y)*a (35*y)<Q 2 (15*x)*(210*y)*j*modulus j)

theorem tie_odd_uniform :
    ∃ w, ∀ n t x, Prior n → w≤t → 0<x → OddSupport 3 5 t x → 15*(t*x)<n →
      a (2*(15*(t*x)))=modulus (2*(15*(t*x))) →
      a (15*(t*x)-1)<2*Q 2 (15*(t*x)) → TieOddWitness t x := by
  obtain ⟨w,hw⟩ := tie_paid_uniform
  refine ⟨200000000+2*w,?_⟩
  intro n t x h ht hx hc hn hm hu
  obtain ⟨d,hd,hj,he,hh⟩ := h.tie_fifteen_refined (by omega) hx hc hn hm hu
  rcases hh with ho|⟨y,rfl,hy,hc',_⟩
  · exact .inl ⟨d,hd,hj,ho,he⟩
  have hv := Nat.mul_le_mul_right x (by omega : 2*w≤t)
  rw [Nat.mul_assoc] at hv
  obtain ⟨j,hi,hj',ho,ha⟩ := h.tie_weight_down hy hc' (by omega) (by omega) (by omega) he
    (fun j hi _=>hw n j x h hx (by omega))
  exact .inr ⟨y,j,hd,hj,hc',he,hi,hj',ho,ha⟩

theorem tie_odd_earlier :
    ∃ w, ∀ q t x, Peak 2 q (15*(t*x)) → w≤t → 0<x → OddSupport 3 5 t x →
      (test 2 q (15*(t*x))).oneSided (a (15*(t*x)-1)+2) →
      ¬JumpAlternative 2 q (15*(t*x)) → ¬TieOddWitness t x →
      FailedComposite 2 q (15*(t*x)) ∧ Earlier (2*q*(15*(t*x))) := by
  obtain ⟨w,hw⟩ := tie_odd_uniform
  refine ⟨w+2,?_⟩
  intro q t x h ht hx hc hs he hv
  have h₁ := Nat.le_mul_of_pos_right t hx
  have hz : 26≤15*(t*x) := by omega
  apply h.test_descent hz (Nat.not_prime_mul (by decide) (by omega))
  intro hf
  have hq := h.pair.right.large
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<15*(t*x))
  have hm := (h.step_resets (by omega) (by omega) hs hf).2.1
  apply hv
  apply hw _ _ _ h.before (by omega) hx hc hn hm
  have hg : G 2 q (15*(t*x))≤Q 2 (15*(t*x)) := Nat.le_of_dvd
    (q_pos (by decide) (by omega)) (Nat.gcd_dvd_left ..)
  exact Nat.lt_of_not_ge fun hh=>he (h.binary_alternative hz hs hf (by omega))

end A211384Rounding
#print axioms A211384Rounding.tie_odd_uniform
#print axioms A211384Rounding.tie_odd_earlier
