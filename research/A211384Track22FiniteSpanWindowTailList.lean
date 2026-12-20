import A211384Track22FiniteSpanWindowTailMinimum

/-!
# A deletion list for the exceptional supports
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_tail_gap (hx : SpanHalf x v) (ht : ¬SpanFiveWindow (58^4) (210*x))
    (hp : IsPrime p) (hh : 7<p) (hd : p∣210*x) :
    (p=11 ∧ x=11*v) ∨ (p=13 ∧ x=13*v) ∨ 58^4*3≤p := by
  have h₃ : Factor (210*x) 3 := ⟨threePrime,by omega⟩
  have h₅ : Factor (210*x) 5 := ⟨fivePrime,by omega⟩
  have h₇ : Factor (210*x) 7 := ⟨sevenPrime,by omega⟩
  have h₁ := lane_small_prime hp (by omega)
  have h₂ : Factor (210*x) p := ⟨hp,hd⟩
  by_cases he : 58^4*3≤p
  · exact .inr (.inr he)
  rcases hx with hx|hx
  · by_cases hf : p=11
    · exact .inl ⟨hf,hx⟩
    exact False.elim (ht ⟨3,5,7,11,p,h₃,h₅,h₇,⟨elevenPrime,by omega⟩,h₂,by omega,by omega,
      by omega,by omega,by omega,by omega⟩)
  by_cases hf : p=13
  · exact .inr (.inl ⟨hf,hx⟩)
  have h₁₃ : Factor (210*x) 13 := ⟨thirteenPrime,by omega⟩
  by_cases hg : p<13
  · exact False.elim (ht ⟨3,5,7,p,13,h₃,h₅,h₇,h₂,h₁₃,by omega,by omega,
      by omega,by omega,hg,by decide⟩)
  exact False.elim (ht ⟨3,5,7,13,p,h₃,h₅,h₇,h₁₃,h₂,by omega,by omega,
    by omega,by omega,by omega,by omega⟩)

theorem span_tail_list (hx : SpanHalf x v) (hv : 0<v)
    (ht : ¬SpanFiveWindow (58^4) (210*x)) :
    ∃ l : List Nat, l.Pairwise (· > ·) ∧ SpanFiveSkip (58^4) l ∧
      (∀ i∈l, 15≤ i ∧ 200000*i≤x) ∧ 0<fee 3 l ∧ SpanThreeRest x v (fee 3 l) := by
  have hx' : 0<x := by unfold SpanHalf at hx;omega
  obtain ⟨l,ho,hl⟩ := span_removals (p:=3) (by omega : 0<140*x)
  let L := l.filter (fun i=>decide (14*i<140*x))
  have hm : ∀ i∈L, Removed 3 (140*x) i := fun i hi=>(hl _).mp (List.mem_filter.mp hi).1
  have hu : ∀ i∈L, ∃ p, Factor (210*x) p ∧ 2<p ∧ 140*x=p*i ∧ 15≤ i ∧ 200000*i≤x := by
    intro i hi
    obtain ⟨p,hp,_,he⟩ := hm i hi
    have h₀ := of_decide_eq_true (List.mem_filter.mp hi).2
    have hh : 14<p := Nat.lt_of_mul_lt_mul_right (by omega : 14*i<p*i)
    have hd := (hp.coprime_of_not_dvd (by
      intro h;have := Nat.le_of_dvd (by decide : 0<4) h;omega)).dvd_of_dvd_mul_left
      (show p∣4*(35*x) from ⟨i,by omega⟩)
    have hd' : p∣210*x := by rw [show 210*x=6*(35*x) by omega];exact Nat.dvd_mul_left_of_dvd hd _
    have hk := span_tail_gap hx ht hp (by omega) hd'
    have hh' : 58^4*3≤p := by omega
    have h₁ := Nat.mul_le_mul_right i hh'
    obtain ⟨w,hw⟩ := (hp.coprime_of_not_dvd (by
      intro h;have := Nat.le_of_dvd (by decide : 0<35) h;omega)).dvd_of_dvd_mul_left hd
    have h₂ : i=140*w := Nat.mul_left_cancel (by omega : 0<p)
      (by rw [Nat.mul_left_comm p 140,←hw,←he])
    have h₃ : 0<w := by by_contra! hh;rw [Nat.eq_zero_of_le_zero hh,Nat.mul_zero] at hw;omega
    exact ⟨p,⟨hp,hd'⟩,by omega,he,by omega,by omega⟩
  have h₁ : SpanFourSet (210*x) (140*x) L := by
    intro i hi
    obtain ⟨p,hp,hp',he,_⟩ := hu i hi
    exact ⟨p,hp,hp',he⟩
  refine ⟨L,ho.filter _,h₁.five_skip (by omega) ht,?_,fee_pos (by omega) (by omega) hm,?_⟩
  · intro i hi
    obtain ⟨_,_,_,_,hi⟩ := hu i hi
    exact hi
  intro y j hj ha hb he
  have h₂ := hj.large
  have h₃ := lane_small_prime hj (by omega)
  by_cases h₄ : j≤7
  · rcases (show j=5 ∨ j=7 by omega) with rfl|rfl <;> omega
  have hd : j∣210*x := ⟨6*y,by rw [Nat.mul_left_comm j];omega⟩
  rcases span_tail_gap hx ht hj (by omega) hd with ⟨rfl,_⟩|⟨rfl,_⟩|hh
  · omega
  · omega
  right;right;right
  have hy : 0<y := Nat.pos_of_mul_pos_left (by omega : 0<j*y)
  have h₄ := Nat.mul_lt_mul_of_pos_right (by omega : 14<j) hy
  apply fee_dvd
  apply List.mem_filter.mpr
  exact ⟨(hl _).mpr ⟨j,hj,by omega,by rw [Nat.mul_left_comm j];omega⟩,
    decide_eq_true (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.span_tail_gap
#print axioms A211384Rounding.span_tail_list
