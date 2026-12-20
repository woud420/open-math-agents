import A211384Track22FiniteSpanWindowFiveOdd

/-!
# A five-prime window at odd high-slot bases
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_five_odd_high (h : Prior n) (hp : IsPrime p) (hh : 2<p)
    (hv : 0<v) (hn : p*v≤n) (he : SpanAbove (p*v) p) (hd : ¬2∣p*v)
    (hc : SmallFour (p*v))
    (ha : a (p*v)=modulus (p*v)) (hb : a (2*(p*v))=modulus (2*(p*v)))
    (ht : ¬SpanFiveWindow ((2*p)^4) (p*v)) :
    8*a (2*(p*v))≤a (p*v-1)^3 := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  obtain ⟨l,ho,hl⟩ := span_odd_set (by omega : 2<p) (by omega : 0<v) he
  have h₇' : p*p<v := by
    obtain ⟨q,r,s,t,hq,hr,hs,ht,h₁,h₂,h₃⟩ := hc
    have hp' : 2<q := by
      have := hq.prime.large
      have : q≠2 := by intro h;subst q;exact hd hq.dvd
      omega
    have hp'' := he q hq hp'
    have h₈ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<p) hv) (hq.triple hr hs h₁ h₂)
    have h₉ := Nat.mul_le_mul hp'' (Nat.mul_le_mul (by omega : p+1≤r) (by omega : p≤s))
    have := Nat.le_of_mul_le_mul_left (Nat.le_trans h₉ h₈) (by omega : 0<p)
    rw [Nat.succ_mul] at this
    omega
  have h₇ : p*p<2*v := by omega
  have h₁₀ := Nat.mul_le_mul_right p (by omega : 2≤p)
  have h₈ : 1<2*v/p := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by omega)
  have h₉ := Nat.div_le_self (2*v) p
  obtain ⟨ho',hs⟩ := span_five_virtual ⟨hp,v,rfl⟩ (by omega) (by omega : 0<2*v)
    (fun _ hi=>hl.entry (by omega) (by omega) hi) ho ht (by
      intro i hi
      obtain ⟨r,_,hr,er,_⟩ := hl.entry (by omega) (by omega) hi
      exact span_virtual_lt (by omega) h₇ hr er)
  have h₁ := h.span_five_window_full (m:=1) (by omega : 0<p) (.inr ⟨odd_prime_not_even hp hh, rfl⟩) hs ho' h₈
    (by omega) (by
      intro i hi
      obtain ⟨_,_,_,_,hi⟩ := hl.entry (by omega) (by omega) hi
      exact hi) (by
        intro front hm hw hy u _ hu hi
        rw [Nat.one_mul]
        exact (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
          (h.span_window_five_odd hn hp hh (by omega) hl hm hw hy (by omega) hi))
  rw [Nat.one_mul] at h₁
  have h₂ := (Nat.le_div_iff_mul_le (by decide : 0<3)).mp h₁
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (positive (by omega : 0<2*v))
    (fee_pos (by omega) (by omega : 0<2*v) (by
      intro i hi
      obtain ⟨r,hr,hh,he⟩ := (hl i).mp hi
      exact ⟨r,hr,by omega,he⟩))) (hl.single hp (by omega) (by omega) he hd ha hb)
  rw [Nat.pow_succ']
  exact Nat.le_trans (Nat.mul_le_mul (by decide : 8≤a 2*3) h₄)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul (term_mono (by omega : 2*v≤p*v-1)) h₂))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_five_odd_high
