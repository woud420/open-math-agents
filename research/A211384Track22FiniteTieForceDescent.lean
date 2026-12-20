import A211384Track22FiniteTieForceTriple

/-!
# Three distinct small prime divisors are necessary for every large peak of fixed least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_deep_triple_descent (r b k : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q x, Peak p q (r*x) → TieLeast r (r*x) → w≤x → ¬Nat.Prime (r*x) →
      (test p q (r*x)).oneSided (a (r*x-1)+2) →
      a (r*x-1)<2*(slots p q (r*x)+1) → ¬TieDeepTriple r x b k →
      FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  obtain ⟨w,hw⟩ := tie_deep_triple_uniform r b 1 k 0 hb
  refine ⟨w+27,?_⟩
  intro p q x h hr hx hc hs hh he
  have hr' := hr.1.large
  have hu := Nat.le_mul_of_pos_left x (by omega : 0<r)
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht := h.modulus_square_high (by omega) hs hf hh
  apply he
  apply hw _ x (r*x-1) (r*x-1) h.before hr (by omega) (by omega) (by omega) (by omega)
  simpa [Nat.pow_two] using ht

theorem TieDeepTriple.factors (h : TieDeepTriple p x b k) (hx : 0<x) :
    ∃ r s t, Factor x r ∧ Factor x s ∧ Factor x t ∧ r<s ∧ s<t ∧ t^(k+1)<x := by
  obtain ⟨l,f,y,hl,ho,hh,_⟩ := h
  obtain _|⟨i,_|⟨j,_|⟨u,l⟩⟩⟩ := l <;> try simp at hl
  have he : ∀ d∈i::j::u::l, ∃ r, Factor x r ∧ x=r*d ∧ r^(k+1)<x := by
    intro d hd
    obtain ⟨⟨r,hr,_,hm⟩,hv,_,_,_,_,ht,_⟩ := hh d hd
    have h₁ := hr.large
    have h₂ := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
    have h₃ : r≤x/f d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hv h₂)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd h₂ hv)) (Nat.le_of_eq hm.symm)
    exact ⟨r,⟨hr,⟨d,hm⟩⟩,hm,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h₃ _) ht⟩
  obtain ⟨r,hr,he₁,_⟩ := he i (.head _)
  obtain ⟨s,hs,he₂,_⟩ := he j (.tail _ (.head _))
  obtain ⟨t,ht,he₃,hh₃⟩ := he u (.tail _ (.tail _ (.head _)))
  exact ⟨r,s,t,hr,hs,ht,span_remove_lt hx he₁ he₂ ((List.pairwise_cons.mp ho).1 _ (.head _)),
    span_remove_lt hx he₂ he₃ ((List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 _ (.head _)),hh₃⟩

end A211384Rounding
#print axioms A211384Rounding.tie_deep_triple_descent
#print axioms A211384Rounding.TieDeepTriple.factors
