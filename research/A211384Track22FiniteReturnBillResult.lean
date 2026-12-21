import A211384Track22FiniteReturnBillSlots

/-!
# A large interior or extra slot gives descent in all four small gaps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_gap_tight (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (hm : ReturnGap q z) :
    slots 2 q z = 1 ∧ a (2*q*z) = modulus (2*q*z) ∧
    interior 2 z ≤ 2*Q 2 (z-1) ∧ (2*Q 2 (z-1) ≤ interior 2 z →
      a (q*z-1)<Q q z*(a (z-1)+2) ∧ Q 2 (z-1)*(interior q z+1)<a (2*q)) := by
  have ht := h.return_gap_large hz hs hf hm
  obtain ⟨hl,hw⟩ := h.return_bill_slots hz hs hf ht
  refine ⟨hl,hw,Nat.le_of_not_gt (fun hv=>ht (h.pack_large hz hs hf (.inl hv)).1),?_⟩
  intro hi
  have hu := h.pack_first hz hs hf hi
  have hv := (Nat.lt_of_not_ge (fun hn=>ht ⟨hu,hn⟩))
  obtain ⟨ha,hc⟩ := ((h.crossing (by omega)).ridge_iff (by omega) hs).mp hf
  have hx := h.symm.crossing (by omega)
  have hy : (test q 2 z).first (a (z-1)+2)<2*K q z := by
    simp only [Test.first,Test.second,test,G] at hv ⊢
    rwa [Nat.gcd_comm]
  exact ⟨hx.pack_width (oneSided_swap hs) (hx.reset hc ha (by omega)) hy,
    (h.pack_short_right hz hs hf hv).2 hi⟩

theorem Peak.return_gap_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hm : ReturnGap q z)
    (hi : 1<slots 2 q z ∨ 2*Q 2 (z-1)< interior 2 z ∨
      2*Q 2 (z-1)≤ interior 2 z ∧ a (2*q)≤Q 2 (z-1)*(interior q z+1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have ⟨hl,_,hu,hv⟩ := h.return_gap_tight hz hs hf hm
  rcases hi with hi|hi|⟨hi,hj⟩
  · omega
  · omega
  exact Nat.not_le_of_lt (hv hi).2 hj

end A211384Rounding
#print axioms A211384Rounding.Peak.return_gap_tight
#print axioms A211384Rounding.Peak.return_gap_descent
