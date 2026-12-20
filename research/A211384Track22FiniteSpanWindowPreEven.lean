import A211384Track22FiniteSpanWindowPreEvenFront

/-!
# An even predecessor must contain five odd primes within a fixed ratio
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b i : Nat}

theorem span_pre_modulus (hp : IsPrime p) (hy : 0<y) (hl : ∀ d,d∈l ↔ Removed p y d) :
    modulus (p*y)≤fee p l*a y := by
  have hd : K p y∣fee p l := by
    apply Classical.byContradiction
    intro he
    obtain ⟨r,j,hr,hn,hj,hh⟩ := factor_missing hp hy he
    exact hh (Nat.dvd_trans (residual_dvd ..) (fee_dvd ((hl j).mpr ⟨r,hr,hn,hj⟩)))
  have hf := fee_pos (by have := hp.large;omega) hy (fun j h => (hl j).mp h)
  rw [←pitch hp.large hy]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hd)

theorem Prior.span_pre_even (h : Prior n) (hn : 210*x≤n) (hd : SpanNear x v b (2*y))
    (hc : SpanHalf x v) (hv : 0<v) (hp : SpanTailPay x v b)
    (hf : FiveOdd (2*y)) : SpanFiveWindow 1296 (2*y) := by
  have h₀ := hd.1
  have hx : 11≤x := by unfold SpanHalf at hc;omega
  obtain ⟨l,ho,hl⟩ := span_removals (p:=2) (by omega : 0<y)
  have hm := span_pre_modulus twoPrime (by omega : 0<y) hl
  have hu := term_mono (by omega : y≤105*x-3)
  have hw : a (28*x)*a (140*v)<48*b*fee 2 l := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (105*x-3))
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hd.2 (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans hm (Nat.mul_le_mul_left _ hu))))
      (Nat.le_of_eq (by ac_rfl)))
  have ha : ∀ i∈l, Removed 2 y i ∧ 300≤ i := fun _ hi =>
    ⟨(hl _).mp hi,hd.remove_lower hc hv hf twoPrime ((hl _).mp hi)⟩
  have ht : SpanFourSet (2*y) y l := by
    intro i hi
    obtain ⟨r,hr,hr',er⟩ := (ha i hi).1
    have := hr.large
    exact ⟨r,⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,er⟩ _⟩,by omega,er⟩
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hw
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hp.paid
      (Nat.le_mul_of_pos_left _ (positive (by omega : 0<28*x)))) hw)
  | cons i l =>
    obtain ⟨r,fr,hr,er⟩ := ht i (.head _)
    have hr' := (hd.odd hc hv fr (by omega)).1
    have hi := (ha i (.head _)).2
    have h₁ := Nat.mul_le_mul_right i hr'
    have h₂ := hp.lower i (by omega) (by omega)
    by_contra hg
    have h₃ : fee 2 l*a 2≤a (28*x) := by
      rw [← Nat.one_mul (fee 2 l*a 2)]
      apply h.span_five_binary_full twoPrime (.inl ⟨rfl,rfl⟩)
        (ht.five_skip (by omega) hg) ho (by omega) (by omega)
        (by intro u hu;have := (ha u (.tail _ hu)).2;omega)
      intro front hm' hs hw' w _ hw'' hh
      rw [Nat.one_mul]
      apply h.span_pre_even_front hn (by omega) hd hc hv _ hm' _ hw'' hh
      · intro j hj
        exact ha j (List.mem_cons.mpr ((List.mem_cons.mp hj).imp_right (fun e=>hs e)))
      exact List.pairwise_cons.mpr ⟨fun _ hi=>(List.pairwise_cons.mp ho).1 _ (hs hi),hw'⟩
    have h₄ := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by decide : 0<2))) h₃
    rw [fee_cons] at hw
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₄ h₂)) hw

end A211384Rounding
#print axioms A211384Rounding.span_pre_modulus
#print axioms A211384Rounding.Prior.span_pre_even
