import A211384Track22FiniteSpanWindowPreOddFront

/-!
# An odd predecessor must contain five prime divisors in a least-prime window
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {b : Nat}

set_option maxHeartbeats 900000 in
theorem Prior.span_pre_odd (h : Prior n) (hn : 210*x≤n) (hd : SpanNear x v b (p*y))
    (hx : SpanHalf x v) (hv : 0<v) (hb : SpanTailPay x v b)
    (hf : FiveOdd (p*y)) (hp : IsPrime p) (hh : 2<p)
    (he : SpanAbove (p*y) p) (ho : ¬2∣p*y) :
    SpanFiveWindow ((2*p)^4) (p*y) := by
  by_contra ht
  have h₀' := hd.1
  have h₁' : x≤13*v ∧ 11≤x := by clear ht;unfold SpanHalf at hx;omega
  have hy : 0<y := Nat.pos_of_mul_pos_left (by omega : 0<p*y)
  have hc : SmallFour (p*y) := by
    obtain ⟨q,r,s,t,u,hq,hr,hs,ht,_,_,h₁,h₂,h₃,_⟩ := hf.ordered
    exact ⟨q,r,s,t,hq,hr,hs,ht,h₁,h₂,h₃⟩
  have h₀ := Nat.mul_le_mul_right y (by omega : 3≤p)
  obtain ⟨hy',hc'⟩ := small_four_not_prime hp hy hc
  obtain ⟨l,hl,hl'⟩ := span_removals (p:=p) hy
  have hl'' : ∀ i∈l, ∃ r, Factor (p*y) r ∧ p<r ∧ y=r*i ∧ 1< i := by
    intro i hi
    obtain ⟨r,fr,hr,er,ha,_⟩ := span_odd_remove he ho hy' hc' ((hl' _).mp hi)
    exact ⟨r,fr,hr,er,ha⟩
  have h₇ : p*p<y := by
    obtain ⟨q,r,s,t,hq,hr,hs,ht,h₁,h₂,h₃⟩ := hc
    have hp' : 2<q := by
      have := hq.prime.large
      have : q≠2 := by intro h;subst q;exact ho hq.dvd
      omega
    have hp'' := he q hq hp'
    have h₈ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<p) hy) (hq.triple hr hs h₁ h₂)
    have h₉ := Nat.mul_le_mul hp'' (Nat.mul_le_mul (by omega : p+1≤r) (by omega : p≤s))
    have := Nat.le_of_mul_le_mul_left (Nat.le_trans h₉ h₈) (by omega : 0<p)
    rw [Nat.succ_mul] at this
    omega
  have h₈ : 1<y/p := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr
    (Nat.le_trans (Nat.mul_le_mul_right p (by omega : 2≤p)) h₇.le)
  have h₉ := Nat.div_le_self y p
  obtain ⟨ho',hs⟩ := span_five_virtual ⟨hp,y,rfl⟩ hh hy hl'' hl ht (by
    intro i hi
    obtain ⟨r,_,hr,er,_⟩ := hl'' i hi
    exact span_virtual_lt hh h₇ hr er)

  have h₁ : ∀ i∈l, 300≤ i ∧ p*i<y := by
    intro i hi
    obtain ⟨_,_,_,_,_,ha⟩ := span_odd_remove he ho hy' hc' ((hl' _).mp hi)
    exact ⟨hd.remove_lower hx hv hf hp ((hl' _).mp hi),ha⟩
  have hp' := (hd.odd hx hv ⟨hp,y,rfl⟩ (by omega)).1
  have h₂ : 48*b*(fee p l*a 2)≤a (105*x-3)*a (28*x) := by
    apply h.span_five_binary_full hp (.inr ⟨by omega,rfl⟩) hs ho' h₈ (by omega)
      (by intro i hi;have := (h₁ i hi).1;omega)
    intro front hm hw hy u _ hu hi
    exact h.span_pre_odd_front hp hp' hn (by omega) hb hm hy (fun _ hh=>h₁ _ (hw hh))
      (by omega) hi
  have h₃ := span_pre_modulus hp hy hl'
  have h₄ := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
    (positive (by decide : 0<2)))) h₂
  have h₅ := Nat.mul_le_mul_right y hp'
  have h₆ := term_mono (by omega : y≤140*v)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₄ h₆))) hd.2

end A211384Rounding
#print axioms A211384Rounding.Prior.span_pre_odd
