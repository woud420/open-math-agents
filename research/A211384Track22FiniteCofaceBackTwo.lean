import A211384Track22CofaceOddFit
import A211384Track22FiniteCofaceBackChoice

/-!
# The remaining pair of primes at a nearby reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.back_two_left (h : Prior n) (hx : 14≤x)
    (hn : 5*(2*x)≤n) (ha : TallJump 5 (2*x))
    (ht : TwoSpans d) (hu : 5*x≤d+2) (hd : d<5*x)
    (h₃ : ¬3∣d) (h₅ : ¬5∣d) (hy : a (2*x-1)^2<a d)
    (hk : 7*K 5 (2*x)≤a d) :
    ∃ i, 1< i ∧ d=2*(7*i) ∧ Q 2 (7*i)=Q 2 i ∧ G 2 7 i=1 := by
  obtain ⟨p,r,i,hp,hr,hl,hi,rfl,hg,_,he,_⟩ := ht
  have hp' := hp.large
  have hv := Nat.mul_le_mul_right i hl.le
  have h₂ : p=2 := by
    by_contra h₂
    have hh := Nat.mul_le_mul_right (r*i) (show 3≤p by omega)
    have hq : Q p i≤a (p*i) :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0< i))) (Nat.le_of_eq (quot p i))
    rw [←quot p (r*i),he,Nat.pow_two] at hy
    exact Nat.not_le_of_lt hy
      (Nat.mul_le_mul (Nat.le_trans hq (term_mono (by omega))) (term_mono (by omega)))
  subst p
  have hr' : r=7 := by
    have ho := odd_prime_not_even hr (by omega)
    have hw : r≠9 := by rintro rfl;have := hr.factors 3 (by decide);omega
    have hd' := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right r i) 2
    have h3 : r≠3 := fun h=>h₃ (by subst r;exact hd')
    have h5 : r≠5 := fun h=>h₅ (by subst r;exact hd')
    by_contra he'
    have ht := h.back_binary_price hx hn ha hr hi (by omega) hu hd
    rw [←he,quot] at ht
    omega
  subst r
  exact ⟨i,hi,rfl,he,hg⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.back_two_left
