import A211384Track22SevenTriple

/-!
# A cubic transfer at every prime multiplier above seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem sevenPrime : IsPrime 7 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have := Nat.le_of_dvd (by decide : 0<7) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0<7)
  have he : d≠2 := by rintro rfl;exact (by decide : ¬2∣7) hd
  have hf : d≠3 := by rintro rfl;exact (by decide : ¬3∣7) hd
  have hh : d≠4 := by rintro rfl;exact (by decide : ¬4∣7) hd
  have hi : d≠5 := by rintro rfl;exact (by decide : ¬5∣7) hd
  have hj : d≠6 := by rintro rfl;exact (by decide : ¬6∣7) hd
  omega

theorem cubic_source (hx : 20≤x) (hp : IsPrime p) (hl : 7<p) :
    ∃ d, 7*x≤2*d ∧ d≤4*x ∧ (11*d≤3*(p*x) ∨ 15*d≤7*(p*x) ∧ p*x≤3*d) := by
  have ho := odd_prime_not_even hp (by omega)
  have hn : p≠9 := by
    rintro rfl
    have := hp.factors 3 (by decide)
    omega
  by_cases he : p=11
  · subst p
    exact ⟨4*x,by omega,by omega,.inr (by omega)⟩
  have := Nat.mul_le_mul_right x (by omega : 13≤p)
  exact ⟨(7*x+1)/2,by omega,by omega,.inl (by omega)⟩

theorem Prior.cubic_seven (h : Prior n) (hx : 20≤x) (hp : IsPrime p) (hl : 7<p)
    (hn : 2*(7*(p*x))<n) (hc : Q 2 x≤b) (hh : Q 2 (7*(p*x))≤b) :
    Q 7 x^3≤b^5*(Q 7 (p*x)*Q 7 (p*x)) := by
  obtain ⟨d,hd,hv,ht⟩ := cubic_source hx hp hl
  have hy := Nat.mul_le_mul_right x (by omega : 8≤p)
  have hu := h.seven_cubic (by omega : 1<d) (by omega : 0<p*x) ht hn hh
  have hw := h.seven_cubic (by omega : 1<2*x) (by omega : 0<p*x) (.inl (by omega)) hn hh
  have hr : Q 7 x≤b*(Q 2 (2*x)*Q 2 d) := by
    have hi := Nat.mul_le_mul_right (a x) hc
    rw [quot] at hi
    have hi' := Nat.mul_le_mul_left (Q 2 (2*x)) hi
    rw [quot,show 2*(2*x)=4*x by omega] at hi'
    have hs := Nat.mul_le_mul_left (Q 2 d) (Nat.le_trans (term_mono hv) hi')
    rw [quot] at hs
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot,Nat.mul_comm b,Nat.mul_comm (Q 2 (2*x)),Nat.mul_assoc,
      Nat.mul_assoc]
    exact Nat.le_trans (term_mono hd) hs
  have hi := Nat.pow_le_pow_left hr 3
  rw [Nat.mul_pow,Nat.mul_pow] at hi
  have hs := Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hu))
  rw [Nat.mul_mul_mul_comm b (Q 7 (p*x)),←Nat.pow_two b,←Nat.mul_assoc,←Nat.pow_add] at hs
  exact hs

end A211384Rounding
#print axioms A211384Rounding.sevenPrime
#print axioms A211384Rounding.cubic_source
#print axioms A211384Rounding.Prior.cubic_seven
