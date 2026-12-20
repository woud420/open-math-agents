import A211384Track22FiniteTernaryDescent
import A211384Track22FiniteSpanSix

/-!
# The possible supports of a weighted obstruction with four odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FifthFactor (d : Nat) :=
  ∃ p r s t j, Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧ Factor d j ∧
    2<p ∧ p<r ∧ r<s ∧ s<t ∧ j≠p ∧ j≠r ∧ j≠s ∧ j≠t

def CloseFour (d : Nat) :=
  ∃ p r s t x, IsPrime p ∧ IsPrime r ∧ IsPrime s ∧ IsPrime t ∧ 0<x ∧ 5≤p ∧
    p<r ∧ r<s ∧ s<t ∧ t<7*p ∧ (11≤r → t<6*p) ∧
    SpanSupport p r s t x ∧ d=p*(r*(s*(t*x)))

def LaneShape (n d b : Nat) :=
  FifthFactor d ∨ CloseFour d ∨ SmallerFour n d (b^2*d^3)

theorem Prior.lane_shape (h : Prior n) (hi : 1<d) (ho : SpanOdd d)
    (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n) (hu : a u*a v<b*modulus d)
    (hp : SpanPay n d b) (hw : ThirdRange n d (b^2*d^3) 900) :
    LaneShape n d b := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hl,hr,hs,ht⟩ := ho
  obtain ⟨x,hx⟩ := fp.four fr fs ft hr hs ht
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hh : 0<p*(r*(s*(t*x))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  by_cases hc : SpanSupport p r s t x
  · right
    by_cases ha : p=3
    · subst p
      exact .inr (h.ternary_descent fr.prime fs.prime ft.prime hx' hr hs ht hc hx hd he hn hp hw hu)
    have hp' : 5≤p := by have := odd_prime_not_even fp.prime hl;omega
    left
    refine ⟨p,r,s,t,x,fp.prime,fr.prime,fs.prime,ft.prime,hx',hp',hr,hs,ht,?_,?_,hc,hx⟩
    · rw [hx] at hd he hp hu
      exact Nat.lt_of_not_ge fun hf=>Nat.not_lt_of_ge
        (h.span_seven fp.prime fr.prime fs.prime hx' hr hs ht hp' hc hd he hn hp hf) hu
    intro hf
    rw [hx] at hd he hp hu
    exact Nat.lt_of_not_ge fun hg=>Nat.not_lt_of_ge
      (h.span_six fp.prime fr.prime fs.prime hx' hr hs ht hp' hc hd he hn hp hg hf) hu
  left
  unfold SpanSupport at hc
  push Not at hc
  obtain ⟨j,hj,hj',hj'',ha,hb,hd'⟩ := hc
  have hf : Factor d j := ⟨hj,by rw [hx];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact ⟨p,r,s,t,j,fp,fr,fs,ft,hf,hl,hr,hs,ht,hj',ha,hb,hd'⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.lane_shape
