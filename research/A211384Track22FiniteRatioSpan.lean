import A211384Track22FiniteRatioOdd
import A211384Track22FiniteSpanLast

/-!
# A weighted obstruction forces four odd primes or a smaller jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ratio_even (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (hw : 11≤t) (hx : 0<x)
    (hc : OddSupport r s t x)
    (hd : 2*(r*(s*(t*x)))≤2*u) (he : 5*(2*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hb : RatioPay n (2*(r*(s*(t*x)))) b) :
    b*modulus (2*(r*(s*(t*x))))≤a u*a v := by
  have hz := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 4≤s) (Nat.mul_le_mul hw hx))
  apply Nat.le_of_not_lt
  intro hv
  have hh := h.ratio_odd hr hs ht hl hi hj hw hx he hn hb
  have hu := Nat.le_trans (Nat.mul_le_mul_right _ (span_fee hr.large hs.large ht.large hx hc)) hh
  rw [←pitch (by decide : 1<2) (by omega : 0<r*(s*(t*x)))] at hv
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤u)) hu)) hv

theorem Prior.ratio_last (h : Prior n) (hx : 0<x) (hc : OddSupport 3 5 7 x)
    (hd : 210*x≤2*u) (he : 5*(210*x)≤6*v) (hn : v<n)
    (hu : a u*a v<b*modulus (210*x)) :
    a (21*x)*a (35*x)<b*a (42*x) := by
  have hh := span_fee (by decide : 1<3) (by decide : 1<5) (by decide : 1<7) hx hc
  have ha := h.product (by decide : 0<2) (by decide : 0<5)
    (by omega : 1<15*x) (.inr (by decide)) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(35*x)≤5*(15*x))))
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(5*(15*x))≤v))))
  rw [←quot 2 (15*x),←quot 2 (35*x),Nat.mul_right_comm (Q 2 (15*x))] at hb
  have hb' := Nat.le_of_mul_le_mul_right hb (positive (by omega : 0<15*x))
  rw [show 3*(5*(7*x))=105*x by omega, show 5*(7*x)=35*x by omega,
    show 3*(7*x)=21*x by omega, show 3*(5*x)=15*x by omega] at hh
  have hv : a v<b*(Q 2 (35*x)*Q 2 (21*x)*Q 2 (15*x)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (105*x))
    rw [show 210*x=2*(105*x) by omega,←pitch (by decide) (by omega)] at hu
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono (by omega : 105*x≤u)))
      (Nat.lt_of_lt_of_le hu ?_)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
      (Nat.le_of_eq (by ac_rfl))
  have hh' := Nat.lt_of_le_of_lt hb' hv
  have ht := Nat.mul_lt_mul_of_pos_left hh' (positive (by omega : 0<21*x))
  rw [show 42*x=2*(21*x) by omega,←quot 2 (21*x)]
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (15*x)*Q 2 (35*x))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem Prior.ratio_span (h : Prior n) (hi : 1<d) (hd : d≤2*u)
    (he : 5*d≤6*v) (hn : v<n) (hb : RatioPay n d b) (hu : a u*a v<b*modulus d) :
    SpanOdd d ∨ ∃ x, d=210*x ∧ 0<x ∧ OddSupport 3 5 7 x ∧
      a (21*x)*a (35*x)<b*a (42*x) := by
  obtain ⟨p,r,s,t,hp,hr,hs,ht,hp',hr',hs'⟩ := h.ratio_four hi hd he hn hb hu
  by_cases hh : p=2
  · subst p
    obtain ⟨x,hx⟩ := hp.four hr hs ht hp' hr' hs'
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
    have hx' := Nat.pos_of_mul_pos_left (show 0<2*(r*(s*(t*x))) by omega)
    have hx'' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hx'))
    by_cases hc : OddSupport r s t x
    · right
      rw [hx] at hd he hu hb
      have ht' : t<11 := Nat.lt_of_not_ge fun hl =>
        Nat.not_lt_of_ge (h.ratio_even hr.prime hs.prime ht.prime hp' hr' hs' hl hx'' hc hd he hn hb) hu
      have h₁ := lane_small_prime ht.prime (by omega)
      have h₂ := lane_small_prime hs.prime (by omega)
      have h₃ := odd_prime_not_even hr.prime (by omega)
      obtain ⟨rfl,rfl,rfl⟩ := (by omega : r=3 ∧ s=5 ∧ t=7)
      refine ⟨x,by omega,by omega,hc,h.ratio_last (u:=u) hx'' hc (by omega) (by omega) hn ?_⟩
      rwa [show 210*x=2*(3*(5*(7*x))) by omega]
    left
    unfold OddSupport at hc
    push Not at hc
    obtain ⟨j,hj,hj',hj'',ha,hb,hd'⟩ := hc
    have hv : Factor d j := ⟨hj, by rw [hx];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
    have := hj.large
    by_cases h₁ : j<r
    · exact ⟨j,r,s,t,hv,hr,hs,ht,by omega,h₁,hr',hs'⟩
    by_cases h₂ : j<s
    · exact ⟨r,j,s,t,hr,hv,hs,ht,hp',by omega,h₂,hs'⟩
    by_cases h₃ : j<t
    · exact ⟨r,s,j,t,hr,hs,hv,ht,hp',hr',by omega,h₃⟩
    exact ⟨r,s,t,j,hr,hs,ht,hv,hp',hr',hs',by omega⟩
  exact .inl ⟨p,r,s,t,hp,hr,hs,ht,by have := hp.prime.large;omega,hp',hr',hs'⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.ratio_even
#print axioms A211384Rounding.Prior.ratio_last
#print axioms A211384Rounding.Prior.ratio_span
