import A211384Aligned22Power

/-!
# The even side cannot be a prime power and its prime companion is odd
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem side_power (hp : p.Prime) (hp' : 3≤p)
    (hh : a p*V=r^k) (hr : r.Prime) : ¬3∣V ∧ ¬3∣a p := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have ht := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  have h₀ := OMA.A211384.prime_increment _ hp' hp
  have h₁ := hp'.trans (increasing.id_le p)
  refine ⟨?_,by omega⟩
  intro hd
  have he := Nat.prime_three.dvd_of_dvd_pow (show 3∣r^k by rw [←hh];exact dvd_mul_of_dvd_right hd _)
  have hf := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp he
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp (show a p∣r^k by rw [←hh];exact dvd_mul_right ..)
  have hj' : 0<j := by by_contra! hh;rw [show j=0 by omega,pow_zero] at hj;omega
  have : 3∣a p := by rw [hj,←hf];exact dvd_pow_self _ hj'.ne'
  omega

theorem upper_side (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) : ¬2∣l+1 ∧ ¬2∣r ∧ ¬3∣l+1 ∧ (6∣l ∨ l%6=4) := by
  have hh := side_power h.left h.odd (h.top.symm.trans hs) hr
  have he : ¬2∣l+1 := fun hd => hh.1 ((show 3∣a 2 by decide).trans
    ((term_dvd hd).trans h.quotients.2.2.2.2.1))
  have ht := h.left.eq_two_or_odd
  have hq := h.right.eq_two_or_odd
  have hg : 2∣q-p := by have := h.odd;have := h.order;omega
  have h₀ : 4∣p-1 := by
    rw [h.cofactor.1];exact Nat.mul_dvd_mul (show 2∣l by omega) hg
  have h₁ := (show 2∣a 4 by decide).trans (term_dvd h₀)
  obtain ⟨i,j,hi,_,hp,hv,_⟩ := h.upper_power hr hs
  have h₂ := OMA.A211384.prime_increment _ h.odd h.left
  have h₃ : ¬2∣r := by
    intro hd
    have : 2∣a p := by rw [hp];exact dvd_pow hd hi.ne'
    omega
  have h₄ : ¬3∣l+1 := by
    intro hd
    have hz := (show 2∣a 3 by decide).trans ((term_dvd hd).trans h.quotients.2.2.2.2.1)
    exact h₃ (Nat.prime_two.dvd_of_dvd_pow (show 2∣r^j by rw [←hv];exact hz))
  omega

theorem lower_side (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) :
    ¬2∣l ∧ ¬2∣r ∧ ¬3∣l ∧ 3∣V+1 ∧ ¬2∣V := by
  have hq := h.odd.trans h.order.le
  have hh := side_power h.right hq (h.prior.symm.trans hs) hr
  have he : ¬2∣l := fun hd => hh.1 ((show 3∣a 2 by decide).trans
    ((term_dvd hd).trans h.quotients.2.2.2.2.2))
  have ht := h.left.eq_two_or_odd
  have hq' := h.right.eq_two_or_odd
  have hg : 2∣q-p := by have := h.odd;have := h.order;omega
  have h₀ : 4∣q-1 := by
    rw [h.cofactor.2.1];exact Nat.mul_dvd_mul (show 2∣l+1 by omega) hg
  have h₁ := (show 2∣a 4 by decide).trans (term_dvd h₀)
  have h₂ := OMA.A211384.prime_increment _ hq h.right
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp (show a q∣r^k by rw [←hs,h.prior];exact dvd_mul_right ..)
  have hi' : 0< i := by
    by_contra! hz;rw [show i=0 by omega,pow_zero] at hi
    have := hq.trans (increasing.id_le q);omega
  have h₃ : ¬2∣r := by
    intro hd
    have : 2∣a q := by rw [hi];exact dvd_pow hd hi'.ne'
    omega
  have h₄ : ¬2∣V := fun hd => h₃ (Nat.prime_two.dvd_of_dvd_pow
    (show 2∣r^k by rw [←hs,h.prior];exact dvd_mul_of_dvd_right hd _))
  have h₅ : ¬3∣l := fun hd => h₄ ((show 2∣a 3 by decide).trans
    ((term_dvd hd).trans h.quotients.2.2.2.2.2))
  exact ⟨he,h₃,h₅,by have := h.odd_residue he;omega,h₄⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.upper_side
#print axioms A211384Reflect19.Aligned.lower_side
