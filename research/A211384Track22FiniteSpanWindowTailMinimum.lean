import A211384Track22FiniteSpanWindowTailFifth

/-!
# Five odd primes in one of the two predecessor positions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_tail_corner {b : Nat} (h : Prior n) (_hc' : SpanHalf x v)
    (hb : SpanTailPay x v b) (hx : 11≤x) (hn : 210*x≤n)
    (hd : 2*(r*(s*(t*(u*y))))<105*x)
    (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hi : 11≤r) (hl : 17≤s) (hj : s<t) (ho : t<u)
    (hy : 0<y) (hc : SpanFive 2 r s t u y) :
    48*modulus (2*(r*(s*(t*(u*y)))))*b≤a (105*x-3)*a (28*x)*a (140*v) := by
  have h₀ := term_mono (by omega : r*(s*(t*(u*y)))≤105*x-3)
  have h₁ := Nat.mul_le_mul_right (s*(t*(u*y))) hi
  have h₂ := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 18≤t)
    (Nat.mul_le_mul (by omega : 19≤u) hy))
  have h₃ := Nat.mul_le_mul hi (Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 18≤t) hy))
  have h₄ := hb.lower (s*(t*(u*y))) (by omega) (by omega)
  have h₅ := h.span_near_triple (k:=r*(t*(u*y))) (m:=r*(s*(u*y))) (j:=r*(s*(t*y)))
    hn hd hs ht hu hl hj ho (by ac_rfl) (by ac_rfl) (by ac_rfl) (by omega)
  have h₆ := span_delete_five twoPrime (by omega : 1<r) (by omega) (by omega) (by omega) hy hc
  unfold spanFee at h₆
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₆))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₀ h₅) h₄))

theorem Prior.span_tail_five_odd {b : Nat} (h : Prior n) (hc : SpanHalf x v)
    (hv : 0<v) (hn : 210*x≤n) (hb : SpanTailPay x v b) (hd : SpanNear x v b d) :
    FiveOdd d := by
  have hx : 11≤x := by clear hb;unfold SpanHalf at hc;omega
  have hi := hd.1
  obtain ⟨r,s,t,u,j,fr,fs,ft,fu,fj,hl,hr,hs,ht,h₁,h₂,h₃,h₄⟩ :=
    h.span_tail_fifth hc hv hn hb hd
  have hj := fj.prime.large
  by_cases he : j=2
  · subst j
    obtain ⟨m,rfl⟩ := fj.dvd
    obtain ⟨y,hy⟩ := (fr.odd_half hl).four (fs.odd_half (by omega)) (ft.odd_half (by omega))
      (fu.odd_half (by omega)) hr hs ht
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hy
    subst m
    have hw : 0<r*(s*(t*(u*y))) := by omega
    have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hw)))
    have h₅ := hd.ordered hc hv fr fs ft hl hr hs
    by_cases ha : SpanFive 2 r s t u y
    · exact False.elim (Nat.not_lt_of_ge (h.span_tail_corner hc hb hx hn (by omega)
        fs.prime ft.prime fu.prime h₅.1 h₅.2.1 hs ht hy' ha) hd.2)
    unfold SpanFive at ha
    push Not at ha
    obtain ⟨k,hk,hk',hk'',ha,hb,hc',hd'⟩ := ha
    have := hk.large
    exact ⟨r,s,t,u,k,fr,fs,ft,fu,⟨hk,Nat.dvd_trans hk'' (Nat.dvd_mul_left ..)⟩,
      hl,hr,hs,ht,by omega,ha,hb,hc',hd'⟩
  exact ⟨r,s,t,u,j,fr,fs,ft,fu,fj,hl,hr,hs,ht,by omega,h₁,h₂,h₃,h₄⟩

theorem Prior.span_tail_minimum {b : Nat} (h : Prior n) (hv : 0<v)
    (hn : 210*x≤n) (hb : SpanTailPay x v b) (hc : SpanNarrow x v b) :
    SpanNearFive x v b := by
  obtain ⟨hc,ha,d,hd⟩ := hc
  have hh := h.span_tail_five_odd hc hv hn hb hd
  have hl := hd.minimum hc hv hh
  have hi := hd.1
  refine ⟨hc,ha,?_,?_,?_,d,hd,hh,hl⟩
  · intro hy
    have := hl.2 hy
    omega
  · unfold SpanHalf at hc
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.span_tail_corner
#print axioms A211384Rounding.Prior.span_tail_five_odd
#print axioms A211384Rounding.Prior.span_tail_minimum
