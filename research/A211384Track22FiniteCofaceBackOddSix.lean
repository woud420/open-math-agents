import A211384Track22FiniteFourthEarly
import A211384Track22FiniteCofaceBackFour
import A211384Track22CofaceReflectFactor

/-!
# Counting prime factors using the reflected square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem back_root_payment (hd : 1<d) (hs : SmallFour d) (he : a d=modulus d) :
    a d*a (Nat.sqrt d)^(d.primeFactors.card-2)≤∏ r∈d.primeFactors,a (d/r) := by
  have hu : ∀ b, RungCover d 1 b → a d∣b := by
    intro b hb
    rw [he]
    by_contra! hm
    obtain ⟨r,i,hr,hi,hv⟩ := missing_modulus hm
    exact hv (by simpa only [Nat.one_mul] using hb r i hr hi)
  simpa only [Nat.one_mul] using root_product hd hs (by decide : 0<1) hu

theorem back_odd_six (hd : 1<d) (hs : SmallFour d) (he : a d=modulus d)
    (hl : d<5*x) (ho : ¬2∣d) (hv : 5184≤a (Nat.sqrt d))
    (ha : a (2*x-1)^5<5184*a d) : 6≤d.primeFactors.card := by
  have hh := back_root_payment hd hs he
  have hu : a d*a (Nat.sqrt d)^(d.primeFactors.card-2)≤a (2*x-1)^d.primeFactors.card := by
    apply le_trans hh
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hp,hr,_⟩ := Nat.mem_primeFactors.mp hr
    have h : r≠2 := by rintro rfl;exact ho hr
    have hr' := Nat.mul_le_mul_right (d/r) (by have := hp.two_le;omega : 3≤r)
    rw [Nat.mul_div_cancel' hr] at hr'
    exact term_mono (by omega)
  by_contra! ht
  have hy := positive (by omega : 0<2*x-1)
  by_cases hh : 3≤d.primeFactors.card
  · have ht' := Nat.le_trans hv (Nat.le_self_pow (by omega : d.primeFactors.card-2≠0) _)
    rw [Nat.mul_comm 5184] at ha
    exact Nat.not_le_of_lt ha (le_trans (Nat.mul_le_mul_left _ ht')
      (le_trans hu (Nat.pow_le_pow_right hy (by omega))))
  have hl' : 5184≤a (2*x-1) := by
    by_cases hx : 2≤x
    · apply le_trans hv
      apply term_mono
      have hi : Nat.sqrt d<2*x := Nat.sqrt_lt.mpr (by nlinarith)
      omega
    have hh : Nat.sqrt d≤2 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega : d<3*3))
    have := term_mono hh
    rw [show a 2=3 by decide] at this
    omega
  have ha' : a d≤a (2*x-1)^2 := le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by omega : 0<a (Nat.sqrt d)))) (le_trans hu (Nat.pow_le_pow_right hy (by omega)))
  exact Nat.not_le_of_lt ha (le_trans (Nat.mul_le_mul hl' ha')
    (by rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right hy (by decide)))

end A211384Rounding
#print axioms A211384Rounding.back_root_payment
#print axioms A211384Rounding.back_odd_six
