import A211384Track22FiniteReturnBillDrop

/-!
# A tied binary predecessor forces a short interval with no restriction on the jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_bill_binary (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (ht : BothLarge 2 q z) :
    ReturnTerms 2 q z ∧ Q 2 z<Q 2 (z-1) ∧
    (2*Q 2 z<Q 2 (z-1) ∨ 2*Q q z<Q q (z-1)) ∧
    Q q z*Q 2 z<(Q 2 (z-1)-Q 2 z)*(Q q (z-1)-Q q z) := by
  have hc := h.crossing (by omega)
  have hh := h.return_terms hz hs hf ht (h.return_bill_paid hz)
  exact ⟨hh,hh.left hc,hh.drop hc,hh.margin hc⟩

theorem Peak.return_tie_tight (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (he : Q 2 (z-1)≤Q 2 z) :
    interior 2 z ≤ 2*Q 2 z ∧
      (2*Q 2 z ≤ interior 2 z → a (q*z-1)<Q q z*(a (z-1)+2) ∧
        Q 2 z*(interior q z+1)<a (2*q)) := by
  have hh := ((h.strict_or_half hz (by omega) hs hf).1.resolve_left (Nat.not_lt_of_ge he)).1
  by_cases hi : 2*Q 2 z≤ interior 2 z
  · have hu := h.pack_first hz hs hf (hh.symm ▸ hi)
    have ht : (test 2 q z).second (a (z-1)+2)<2*K q z := by
      exact Nat.lt_of_not_ge fun hv=>Nat.not_le_of_lt
        (h.return_bill_binary hz hs hf ⟨hu,hv⟩).2.1 he
    obtain ⟨ha,hc⟩ := ((h.crossing (by omega)).ridge_iff (by omega) hs).mp hf
    have hw := h.symm.crossing (by omega)
    have ht' : (test q 2 z).first (a (z-1)+2)<2*K q z := by
      simp only [Test.first,Test.second,test,G] at ht ⊢
      rwa [Nat.gcd_comm]
    have hv := hw.pack_width (oneSided_swap hs) (hw.reset hc ha (by omega)) ht'
    have hm := h.pack_short_right hz hs hf ht
    rw [hh] at hm
    exact ⟨hm.1,fun hi=>⟨hv,hm.2 hi⟩⟩
  exact ⟨by omega,fun ha=>(hi ha).elim⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_bill_binary
#print axioms A211384Rounding.Peak.return_tie_tight
