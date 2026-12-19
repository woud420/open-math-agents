import A211384Track22EndEither
import A211384Track22FiniteEndGrowth

/-!
# A low doubling quotient at the endpoint forces three distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem end_pair_uniform (b : Nat) :
    ∃ w, ∀ p q x, Prior (2*(p*(q*x))) → IsPrime p → IsPrime q → p<q →
      p≤x → EndCost p q x b → p*(q*x)<w := by
  obtain ⟨u,hu⟩ := doubling_bound (b^2)
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨v,hv⟩ := hg.end_pair_bound b 120
    let t := 120+2*u+v
    refine ⟨t*(t*t)+1,?_⟩
    intro p q x h hp hq hl hx he
    have hh : q≤t ∧ x≤t := by
      by_cases hs : 120≤q
      · obtain ⟨d,hd,hd',hn,hb⟩ := he.either_prime h hp hq hl hx hs
        have := hu _ d h hn hb
        unfold t
        omega
      have := hv p q x h hp hq hl (by omega) he
      unfold t
      omega
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hh.1 hh.2))
  refine ⟨v+1,?_⟩
  intro p q x h
  have := hv _ h
  intros
  omega

theorem endpoint_three (b : Nat) :
    ∃ w, ∀ x, Prior (2*x) → w≤x → Q 2 x≤b → ThreeDistinct x := by
  obtain ⟨u,hu⟩ := low_end_jump b 2
  obtain ⟨v,hv⟩ := end_pair_uniform b
  refine ⟨u+v+3,?_⟩
  intro y h hy hb
  have hh := (hu _ h (by omega) hb).1
  apply Classical.byContradiction
  intro hc
  obtain ⟨p,q,x,hp,hq,hl,hx,rfl,_,_,he,_⟩ := h.step_tie (by omega) (by omega) hh hc
  have ht : p≤x := by
    rcases all_or_extra hp hq (by omega) hc x hx (Nat.dvd_mul_left ..) with h₁|h₁
    · exact Nat.le_of_dvd (by omega) h₁
    have := Nat.le_of_dvd (by omega : 0<x) h₁
    omega
  have ha := Nat.mul_le_mul_right (a (p*(q*x))) hb
  rw [quot,←quot p (q*x),he] at ha
  have hu : EndCost p q x b := by
    have := Nat.mul_le_mul_right (a x) ha
    rw [Nat.mul_assoc b,Nat.mul_right_comm (Q p x),quot] at this
    exact this
  have := hv p q x h hp hq hl ht hu
  omega

theorem endpoint_two_growth (b : Nat) :
    ∃ w, ∀ n x, Prior n → 2*x≤n → w≤x → ¬ThreeDistinct x → b<Q 2 x := by
  obtain ⟨w,hw⟩ := endpoint_three b
  refine ⟨w,?_⟩
  intro n x h hn hx ht
  exact Nat.lt_of_not_ge fun he=>ht (hw x
    (fun p q z hp hz hl=>h p q z hp hz (Nat.lt_of_lt_of_le hl hn)) hx he)

end A211384Rounding
#print axioms A211384Rounding.end_pair_uniform
#print axioms A211384Rounding.endpoint_three
#print axioms A211384Rounding.endpoint_two_growth
