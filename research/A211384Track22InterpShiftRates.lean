import A211384Track22InterpShiftMixed

/-!
# Mixed witnesses for each remaining residue class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 10000 in
theorem Prior.shift_coprime_strong (h : Prior n) (hl : 115≤i) (hn : i<n)
    (ho : ¬2∣i) (ht : ¬3∣i) (hs : ¬ShiftMixed i 20) : 20*a i≤21*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  have hm := (shift_small (by omega : 20+2≤i) hh (by decide)).2
  rcases one_or_two (by omega : 1<i) with ⟨p,x,hp,hx,hc,hu⟩|⟨p,q,x,hp,hq,hg,hx,hc⟩
  · have hn' : 116≤i := by
      apply Nat.le_of_not_lt
      intro h₀
      have h₁ : i=115 := by omega
      have he : 20*a 115≤21*a (115-1) := by decide +kernel
      rw [h₁] at hh
      omega
    have hp' := hp.large
    have hv : 4≤p := by
      by_cases he : p=2
      · exact False.elim (ho ⟨x,by rwa [←he]⟩)
      by_cases he : p=3
      · exact False.elim (ht ⟨x,by rwa [←he]⟩)
      omega
    have := h.shift_quad_large hn' hn hp hx hu hc hv
    omega
  by_cases ha : 1<x
  · exact hs ⟨⟨p,q,x,hp,hq,hg,ha,hc⟩,hm,hh⟩
  rw [show x=1 by omega,Nat.mul_one] at hc
  subst i
  have hv := h.shift_twenty hp hq hl ho ht hn
  have hg' := Nat.mul_le_mul_right (modulus (p*q)) hm
  rw [multiplier_eq (by omega)] at hg'
  exact Nat.not_le_of_lt hv (Nat.le_trans hg' (Nat.mul_le_mul_left _ (semi_mod hp hq)))

theorem Prior.shift_last_strong (h : Prior n) (hl : 115≤i) (hn : i<n)
    (hd : 4∣i) (hs : ¬ShiftMixed i 11) : 11*a i≤12*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  have hm := (shift_small (by omega : 11+2≤i) hh (by decide)).2
  rcases one_or_two (by omega : 1<i) with ⟨p,x,hp,hx,hc,hu⟩|⟨p,q,x,hp,hq,hg,hx,hc⟩
  · have := h.shift_single_large hl hn hp hx hu hc
    omega
  by_cases ha : 1<x
  · exact hs ⟨⟨p,q,x,hp,hq,hg,ha,hc⟩,hm,hh⟩
  rw [show x=1 by omega,Nat.mul_one] at hc
  have hp' := hp.large
  have ho := odd_prime_not_even hq (by omega)
  have ht : p=2 := by
    apply Classical.byContradiction
    intro he
    have := offset_not_even (odd_prime_not_even hp (by omega)) ho
    omega
  rw [ht] at hc
  omega

theorem shift_mixed_four (hl : 115≤i) (hd : 4∣i) (ht : 3∣i)
    (hs : ¬ShiftMixed i 100) : 100*a i≤101*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  have hm := (shift_small (by omega : 100+2≤i) hh (by decide)).2
  exact hs ⟨⟨2,3,i/6,twoPrime,threePrime,by omega,by omega⟩,hm,hh⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_coprime_strong
#print axioms A211384Rounding.Prior.shift_last_strong
#print axioms A211384Rounding.shift_mixed_four
