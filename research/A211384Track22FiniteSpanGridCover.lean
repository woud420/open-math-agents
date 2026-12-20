import A211384Track22FiniteSpanGridPoints

/-!
# Combining projected jumps from all small divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i B : Nat} {l : Finset Nat}

theorem SpanFall.project (h : SpanFall q z) (hi : SpanPoint z i)
    (he : 3*z≤q*i) :
    a (z-1)*a (q*i-2*z)<6*a (q*i) ∧
    a (z-1)*a (q*(2*i))<6*a (q*(2*i)+4*z) := by
  obtain ⟨hp,hz,hf⟩ := h
  let c := (q*i)/(z-1)
  have ha : c*(z-1)≤q*i := Nat.div_mul_le_self ..
  have hb : q*i<(c+1)*(z-1) := by
    rw [Nat.mul_comm (c+1)]
    exact Nat.lt_mul_div_succ _ (by omega : 0<z-1)
  rw [Nat.succ_mul] at hb
  have hc : 3≤c := (Nat.le_div_iff_mul_le (by omega : 0<z-1)).mpr (by omega)
  have h₀ := Nat.sub_mul c 1 (z-1)
  rw [Nat.one_mul] at h₀
  obtain ⟨d,hd,ho,hl,hu⟩ : ∃ d, 2<d ∧ ¬2∣d ∧ q*i≤d*(z-1) ∧ d*(z-1)≤q*i+2*(z-1) := by
    by_cases ho : 2∣c
    · exact ⟨c+1,by omega,by omega,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩
    exact ⟨c+2,by omega,by omega,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega⟩
  obtain ⟨hi,_,r,hr,ho',rfl⟩ := hi
  have hk : d*(r*i-1)<q*(r*i) := by
    have := Nat.mul_le_mul_left q (Nat.mul_le_mul_right i (by omega : 2≤r))
    rw [Nat.mul_left_comm q 2] at this
    omega
  have h₁ := hp.project_rise hr hi (by omega) (.inr ho') hf (by omega) (.inr ho) hk hl
  rw [Nat.mul_left_comm q 2]
  refine ⟨?_,Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _ (term_mono (by omega)))⟩
  have h₄ := Nat.sub_mul d 2 (r*i-1)
  have h₅ := hp.project_fall hr hi (by omega) (.inr ho') hf (by omega : 0<d-2)
    (.inr (by omega)) (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega))) h₅

theorem SpanFall.cover (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ j∈l, SpanGridPoint z B j ∧ (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<k)
    (hi : SpanGridPoint z B i) (hg : SpanGridPoint z B k) (hk : i<k) : (a (z-1))^l.card*a (q*i)≤6^l.card*a (q*k-2*z) := by
  induction l using Finset.strongInductionOn generalizing k with
  | _ l ih =>
    by_cases hl' : l.Nonempty
    · let m := l.max' hl'
      have hm : m∈l := l.max'_mem _
      obtain ⟨hm',hp,hh,hk'⟩ := hl m hm
      have h₀ : (a (z-1))*a (q*m-2*z)≤6*a (q*m+4*z) := by
        rcases hp with hp|⟨r,hp,he⟩
        · exact Nat.le_trans (h.project hp (hm'.low hq)).1.le (Nat.mul_le_mul_left _ (term_mono (by omega)))
        rw [he] at hm' hh ⊢
        exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) (h.project hp (by have h₁ := hi.separate hm' hq hh;rw [Nat.mul_left_comm q 2] at h₁;omega)).2.le
      have h₁ : ∀ j∈l.erase m, SpanGridPoint z B j ∧ (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<m := by
        intro j hj
        obtain ⟨h₂,h₃⟩ := Finset.mem_erase.mp hj
        have h₄ : j≤m := Finset.le_max' l _ h₃
        exact ⟨(hl j h₃).1,(hl j h₃).2.1,(hl j h₃).2.2.1,by omega⟩
      have h₂ := ih (l.erase m) (Finset.erase_ssubset hm) h₁ hm' hh
      rw [← Finset.card_erase_add_one hm,Nat.pow_succ',@Nat.pow_succ' 6,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
      have ha := hm'.separate hg hq hk'
      have hs := Nat.le_trans h₀ (Nat.mul_le_mul_left _ (term_mono (by omega : q*m+4*z≤q*k-2*z)))
      rw [Nat.mul_left_comm (a (z-1)), Nat.mul_assoc 6, Nat.mul_left_comm 6]
      exact Nat.mul_le_mul_left _ hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hl',Finset.card_empty,Nat.pow_zero,Nat.pow_zero]
    have ha := hi.separate hg hq hk
    exact Nat.mul_le_mul_left _ (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.SpanFall.project
#print axioms A211384Rounding.SpanFall.cover
