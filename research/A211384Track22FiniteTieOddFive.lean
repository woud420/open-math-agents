import A211384Track22FiniteTieOddPairs

/-!
# An earlier modulus with at least five odd prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_five_low (hu : 11≤u) (hx : 0<x)
    (hd : 2*(3*(5*(7*(u*x))))≤42*y) :
    8*(2*(3*(5*(7*(u*x)))))*(spanFee 2 3 5 7 (u*x)*Q 2 (3*(5*(7*x))))≤
      a (21*y)*a (14*y)*a (10*y) := by
  have h₁ := even_pair_separate (by omega : 2*3≤7) (by omega : 2*(7*(5*(u*x)))≤14*y)
  have h₂ := even_pair_separate (by omega : 2*5≤u) (by rw [show u*(3*(7*x))=3*(7*(u*x)) by ac_rfl];omega : 2*(u*(3*(7*x)))≤10*y)
  have h₃ := five_even_pay (by omega : 3≤3) (by omega : 5≤5) (by omega : 7≤7)
    (by omega : 7≤u) hx
  have h₄ := term_mono (by omega : 3*(5*(7*(u*x)))≤21*y)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (spanFee 2 3 5 7 (u*x)*Q 2 (3*(5*(7*x)))) h₃)
    (by unfold spanFee;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁) h₂)))

theorem Prior.tie_five_three (h : Prior n) (hx : 0<x)
    (hd : 2*(3*(7*(11*(13*x))))≤42*y) (hn : 42*y<n) :
    8*(2*(3*(7*(11*(13*x)))))*(spanFee 2 3 7 11 (13*x)*Q 2 (3*(7*(11*x))))≤
      a (21*y)*a (14*y)*a (10*y) := by
  have h₁ := even_pair_separate (by omega : 2*3≤7) (by omega : 2*(7*(11*(13*x)))≤14*y)
  have h₂ := h.tie_five_left (by decide : 5≤11) (by decide : 13≤13) (by decide) (by decide)
    (by omega : 6≤3*(7*x)) (by omega) hn
  have h₃ := five_even_pay (by omega : 3≤3) (by omega : 5≤11) (by omega : 7≤7)
    (by omega : 7≤13) hx
  have h₄ := term_mono (by omega : 3*(7*(11*(13*x)))≤21*y)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (spanFee 2 3 7 11 (13*x)*Q 2 (3*(7*(11*x)))) h₃)
    (by unfold spanFee;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁) h₂)))

theorem Prior.tie_five_five (h : Prior n) (hx : 0<x)
    (hd : 2*(5*(7*(11*(13*x))))≤42*y) (hn : 42*y<n) :
    8*(2*(5*(7*(11*(13*x)))))*(spanFee 2 5 7 11 (13*x)*Q 2 (5*(7*(11*x))))≤
      a (21*y)*a (14*y)*a (10*y) := by
  have h₁ := h.tie_five_right (by decide : 11≤11) sevenPrime (by decide : 3≤7) (by decide)
    (by omega : 6≤5*(13*x)) (by omega) hn
  have h₂ := even_pair_separate (by omega : 2*5≤13) (by omega : 2*(13*(7*(11*x)))≤10*y)
  have h₃ := five_even_pay (by omega : 3≤7) (by omega : 5≤5) (by omega : 7≤11)
    (by omega : 7≤13) hx
  have h₄ := term_mono (by omega : 5*(7*(11*(13*x)))≤21*y)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (spanFee 2 5 7 11 (13*x)*Q 2 (5*(7*(11*x)))) h₃)
    (by unfold spanFee;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁) h₂)))

theorem Prior.tie_five_even (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 2<r) (hi : r<s) (hj : s<t) (hk : t<u) (hx : 0<x)
    (hc : SpanFive 2 r s t u x)
    (hd : 2*(r*(s*(t*(u*x))))≤42*y) (hn : 42*y<n) :
    8*(2*(r*(s*(t*(u*x)))))*modulus (2*(r*(s*(t*(u*x)))))≤
      a (21*y)*a (14*y)*a (10*y) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (span_delete_five twoPrime hr.large
    hs.large ht.large hu.large hx hc))
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := lane_small_prime hu (by omega)
  have h₄ := odd_prime_not_even hr (by omega)
  by_cases he : t=7
  · have h₅ : r=3 := by omega
    have h₆ : s=5 := by omega
    subst t r s
    exact tie_five_low (by omega) hx hd
  by_cases hv : 2*s≤u ∨ 9≤s
  · exact h.tie_five_main hr (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hv hx hd hn
  have h₅ : s=7 := by omega
  have h₆ : t=11 := by omega
  have h₇ : u=13 := by omega
  subst s t u
  rcases (by omega : r=3 ∨ r=5) with rfl|rfl
  · exact h.tie_five_three hx hd hn
  exact h.tie_five_five hx hd hn

theorem Prior.tie_five_odd (h : Prior n) (hy : 192≤y) (hn : 42*y<n)
    (hd : 21*y<d) (he : d≤42*y)
    (hu : a (21*y)*a (14*y)*a (10*y)<8*d*modulus d) : FiveOdd d := by
  obtain ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,h₁,h₂,h₃,h₄⟩ :=
    h.tie_five hy hn hd he hu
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
    · exact False.elim (Nat.not_lt_of_ge (h.tie_five_even fp.prime fr.prime fs.prime ft.prime
        hl hr hs ht hv' hc he hn) hu)
    unfold SpanFive at hc
    push Not at hc
    obtain ⟨k,hk,hk',hk'',ha,hb,hc',hd'⟩ := hc
    have := hk.large
    exact ⟨p,r,s,t,k,fp,fr,fs,ft,⟨hk,Nat.dvd_trans hk'' (Nat.dvd_mul_left ..)⟩,
      hl,hr,hs,ht,by omega,ha,hb,hc',hd'⟩
  exact ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,by omega,h₁,h₂,h₃,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.tie_five_low
#print axioms A211384Rounding.Prior.tie_five_three
#print axioms A211384Rounding.Prior.tie_five_five
#print axioms A211384Rounding.Prior.tie_five_even
#print axioms A211384Rounding.Prior.tie_five_odd
