import A211384Track22FiniteSpanWindowHigh

/-!
# A four-point window of width eight times the cube of the smallest prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_least_window (h : Prior n) (hp : IsPrime p) (hh : 2<p)
    (hv : 0<v) (hn : p*v≤n) (he : SpanAbove (p*v) p) (ho : ¬2∣p*v)
    (hc : SmallFour (p*v)) (ha : a (p*v)=modulus (p*v))
    (ht : ¬SpanWindow ((2*p)^3) (p*v)) :
    a (p*v)*a 2≤a (p*v-1)^2 := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  obtain ⟨hv',hc'⟩ := small_four_not_prime hp hv hc
  obtain ⟨l,hl,hl'⟩ := span_removals (p:=p) hv
  have hl'' : ∀ i∈l, ∃ r, Factor (p*v) r ∧ p<r ∧ v=r*i ∧ 1< i := by
    intro i hi
    obtain ⟨r,fr,hr,er,ha,_⟩ := span_odd_remove he ho hv' hc' ((hl' _).mp hi)
    exact ⟨r,fr,hr,er,ha⟩
  have h₇ : p*p<v := by
    obtain ⟨q,r,s,t,hq,hr,hs,ht,h₁,h₂,h₃⟩ := hc
    have hp' : 2<q := by
      have := hq.prime.large
      have : q≠2 := by intro h;subst q;exact ho hq.dvd
      omega
    have hp'' := he q hq hp'
    have h₈ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<p) hv) (hq.triple hr hs h₁ h₂)
    have h₉ := Nat.mul_le_mul hp'' (Nat.mul_le_mul (by omega : p+1≤r) (by omega : p≤s))
    have := Nat.le_of_mul_le_mul_left (Nat.le_trans h₉ h₈) (by omega : 0<p)
    rw [Nat.succ_mul] at this
    omega
  have h₈ : 1<v/p := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr
    (Nat.le_trans (Nat.mul_le_mul_right p (by omega : 2≤p)) h₇.le)
  have h₉ := Nat.div_le_self v p
  obtain ⟨ho',hs⟩ := span_virtual ⟨hp,v,rfl⟩ hh hv hl'' hl ht (by
    intro i hi
    obtain ⟨r,_,hr,er,_⟩ := hl'' i hi
    exact span_virtual_lt hh h₇ hr er)
  have h₁ : ∀ i∈l, 1< i ∧ p*i<v := by
    intro i hi
    obtain ⟨_,_,_,_,ha⟩ := span_odd_remove he ho hv' hc' ((hl' _).mp hi)
    exact ha
  have h₂ := h.span_window_full (m:=1) hp (.inr ⟨by omega, rfl⟩) hs ho' h₈
    (by omega) (fun _ hi=>(h₁ _ hi).1) (by
      intro front hm hw hy u _ hu hi
      rw [Nat.one_mul]
      exact h.span_least_front hp hh hv' hn hm hy (fun _ hh=>h₁ _ (hw hh)) (by omega) hi)
  rw [Nat.one_mul] at h₂
  have h₃ := deletion_bound hp hv hl' (by rw [Nat.one_mul];exact Nat.le_of_eq ha :
    a (p*v)≤1*modulus (p*v))
  rw [Nat.one_mul] at h₃
  rw [←quot p v,Nat.mul_right_comm,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_right _ h₃) h₂)
    (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_least_window
