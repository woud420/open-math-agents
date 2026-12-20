import A211384Track22FiniteHalfFive

/-!
# The large modulus needs five odd primes throughout the interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.half_pair (h : Prior n) (hr : 3≤r) (ht : 7≤t)
    (hi : r<t) (hr' : r=5 → 11≤t)
    (hp : ¬2∣r) (hx : 0<x) (hd : 2*(r*(t*x))≤2*w) (hn : w<n) :
    Q 2 (t*x)*Q 2 (r*x)*a (r*x)≤a w := by
  have hh := Nat.mul_le_mul_right (t*x) hr
  by_cases he : 2*r≤t
  · exact even_pair_separate he (by omega)
  have hi' := Nat.mul_le_mul_right (t*x) (by omega : 6≤r)
  exact h.even_pair_near (by omega) hi hx (by omega) hn

theorem Prior.half_even_five (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 2<r) (hi : r<s) (hj : s<t) (hk : t<u) (hx : 0<x)
    (hc : SpanFive 2 r s t u x)
    (hd : 2*(r*(s*(t*(u*x))))≤2*w) (hn : w<n) :
    8*(2*(r*(s*(t*(u*x)))))*modulus (2*(r*(s*(t*(u*x)))))≤a w^3 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (span_delete_five twoPrime hr.large
    hs.large ht.large hu.large hx hc))
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := lane_small_prime hu (by omega)
  have h₄ := h.half_pair hl (by omega : 7≤t) (by omega) (by omega)
    (odd_prime_not_even hr hl) (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<u) hx))
    (by rw [Nat.mul_left_comm t s];exact hd) hn
  have h₅ := h.half_pair (by omega : 3≤s) (by omega : 7≤u) (by omega) (by omega)
    (odd_prime_not_even hs (by omega))
    (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<t) hx))
    (by exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hd) hn
  have h₆ := five_even_pay hl (by omega : 5≤s) (by omega : 7≤t) (by omega : 7≤u) hx
  have h₇ := term_mono (by omega : r*(s*(t*(u*x)))≤w)
  unfold spanFee
  rw [Nat.pow_succ,Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₇ h₄) h₅)

theorem Prior.half_five_odd (h : Prior n) (hy : 3000≤w) (hn : 2*w+420<n)
    (hd : w<d) (he : d≤2*w)
    (hu : a w^3<8*d*modulus d) : FiveOdd d := by
  obtain ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,h₁,h₂,h₃,h₄⟩ :=
    h.half_five hy hn hd he hu
  have hj := fj.prime.large
  by_cases hv : j=2
  · subst j
    obtain ⟨x,rfl⟩ := fj.dvd
    obtain ⟨v,hx⟩ := (fp.odd_half hl).four (fr.odd_half (by omega)) (fs.odd_half (by omega))
      (ft.odd_half (by omega)) hr hs ht
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
    subst x
    have hw : 0<p*(r*(s*(t*v))) := by omega
    have hv' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hw)))
    by_cases hc : SpanFive 2 p r s t v
    · exact False.elim (Nat.not_lt_of_ge (h.half_even_five fp.prime fr.prime fs.prime ft.prime
        hl hr hs ht hv' hc he (by omega)) hu)
    unfold SpanFive at hc
    push Not at hc
    obtain ⟨k,hk,hk',hk'',ha,hb,hc',hd'⟩ := hc
    have := hk.large
    exact ⟨p,r,s,t,k,fp,fr,fs,ft,⟨hk,Nat.dvd_trans hk'' (Nat.dvd_mul_left ..)⟩,
      hl,hr,hs,ht,by omega,ha,hb,hc',hd'⟩
  exact ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,by omega,h₁,h₂,h₃,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.half_pair
#print axioms A211384Rounding.Prior.half_even_five
#print axioms A211384Rounding.Prior.half_five_odd
