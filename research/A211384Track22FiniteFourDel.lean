import A211384Track22FiniteLaneOdd
import A211384Track22FiniteSpanFifth

/-!
# Four deletion quotients at a doubling reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FourOddSupport (p r s t x : Nat) :=
  ∀ i, IsPrime i → i≠2 → i∣x → i=p ∨ i=r ∨ i=s ∨ i=t

theorem FourOddSupport.double (h : FourOddSupport p r s t x) :
    FourOddSupport p r s t (2*x) := by
  intro i hi ho hd
  rcases (prime_iff.mp hi).dvd_mul.mp hd with he|he
  · have := Nat.le_of_dvd (by decide : 0<2) he
    have := hi.large
    omega
  exact h i hi ho he

theorem FourOddSupport.cost (hc : FourOddSupport p r s t x)
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m)
    (he : a (2*x)=modulus (2*x)) :
    Q 2 x≤Q 2 i*Q 2 j*Q 2 k*Q 2 m := by
  have hv : Q 2 x∣Q 2 i*Q 2 j*Q 2 k*Q 2 m := by
    rw [reset_quotient he]
    apply Classical.byContradiction
    intro hh
    obtain ⟨d,y,hd,ho,hz,hn⟩ := factor_missing twoPrime hx hh
    apply hn
    refine Nat.dvd_trans (residual_dvd ..) ?_
    rcases hc d hd ho ⟨y,hz⟩ with rfl|rfl|rfl|rfl
    · rw [←Nat.mul_left_cancel (by omega : 0<d) (hi.symm.trans hz)]
      exact Nat.dvd_trans (Nat.dvd_mul_right ..)
        (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
    · rw [←Nat.mul_left_cancel (by omega : 0<d) (hj.symm.trans hz)]
      exact Nat.dvd_trans (Nat.dvd_mul_left ..)
        (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
    · rw [←Nat.mul_left_cancel (by omega : 0<d) (hk.symm.trans hz)]
      exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
    rw [←Nat.mul_left_cancel (by omega : 0<d) (hm.symm.trans hz)]
    exact Nat.dvd_mul_left ..
  have h₁ := Nat.pos_of_mul_pos_left (hi ▸ hx : 0<p*i)
  have h₂ := Nat.pos_of_mul_pos_left (hj ▸ hx : 0<r*j)
  have h₃ := Nat.pos_of_mul_pos_left (hk ▸ hx : 0<s*k)
  have h₄ := Nat.pos_of_mul_pos_left (hm ▸ hx : 0<t*m)
  exact Nat.le_of_dvd (by repeat' first | apply Nat.mul_pos | apply q_pos | omega) hv

end A211384Rounding
#print axioms A211384Rounding.FourOddSupport.double
#print axioms A211384Rounding.FourOddSupport.cost
