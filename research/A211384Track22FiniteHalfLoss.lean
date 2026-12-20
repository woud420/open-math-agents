import A211384Track22FiniteHalfTrace

/-!
# The denominator retains distinct prime factors at every inexact near halving
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem NearHalf.share (h : NearHalf p q z y)
    (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    lossDiv p q z=tieShare p q z := by
  rw [share_loss_div hp hq hz,h.2.1]
  simp [residual]

theorem NearHalf.price (h : NearHalf p q z y)
    (hb : a (z-1)+2≤y+b) (hn : Q p z≠2*Q p (q*z)) :
    y<b*lossDiv p q z :=
  Nat.lt_of_not_ge (fun he=>hn (h.exact hb he))

theorem half_loss_uniform (m : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a x≤8*a (x-1) → Q 2 x≠2*Q 2 (q*x) →
      0<y → y^8≤2*x → 0<j → j≤(2*x)^m*a y →
      ShareCount x (residual (lossDiv 2 q x) j) := by
  obtain ⟨w,hw⟩ := half_trace_peak 3 m 2 (by decide)
  refine ⟨w+27,?_⟩
  intro q x y j h hx hs hf hu hn hy he hj hm
  have ha := (h.near_half_binary (by omega) hs hf).resolve_right (Nat.not_lt_of_ge hu)
  have ht := ha.price (b:=2) (by omega) hn
  rw [ha.share (by decide) h.pair.right.large (by omega)] at ht ⊢
  exact (hw q x j y h (by omega) hs hf ht hy he hj hm).count (by omega)

theorem half_loss_descent (m : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a x≤8*a (x-1) → Q 2 x≠2*Q 2 (q*x) →
      0<y → y^8≤2*x → 0<j → j≤(2*x)^m*a y →
      ¬ShareCount x (residual (lossDiv 2 q x) j) →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := half_loss_uniform m
  refine ⟨w+26,?_⟩
  intro q x y j h hx hc hs hu hn hy he hj hm hd
  exact h.test_descent (by omega) hc fun hf=>hd (hw q x y j h (by omega) hs hf hu hn hy he hj hm)

end A211384Rounding
#print axioms A211384Rounding.NearHalf.share
#print axioms A211384Rounding.NearHalf.price
#print axioms A211384Rounding.half_loss_uniform
#print axioms A211384Rounding.half_loss_descent
