import A211384Track22FiniteCofaceBackThree
import A211384Track22FiniteLaneBinary

/-!
# Bounding odd resets with at most three primes and no factor three or five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem back_seven (hp : IsPrime p) (hd : p∣d)
    (h₂ : ¬2∣d) (h₃ : ¬3∣d) (h₅ : ¬5∣d) : 7≤p := by
  have ho : ¬2∣p := fun h=>h₂ (Nat.dvd_trans h hd)
  have hv : ¬3∣p := fun h=>h₃ (Nat.dvd_trans h hd)
  have hw : ¬5∣p := fun h=>h₅ (Nat.dvd_trans h hd)
  have h3 : p≠3 := fun h=>hv (by rw [h])
  have h5 : p≠5 := fun h=>hw (by rw [h])
  have := hp.large
  omega

theorem back_two (ht : TwoSpans d) (hd : d<5*x)
    (h₂ : ¬2∣d) (h₃ : ¬3∣d) (h₅ : ¬5∣d) :
    a d≤a (2*x-1)^2 := by
  obtain ⟨p,q,y,hp,hq,hl,hy,rfl,_,_,he,_⟩ := ht
  have hp' := back_seven hp (Nat.dvd_mul_right p (q*y)) h₂ h₃ h₅
  have hv := Nat.mul_le_mul_right (q*y) hp'
  have hh := Nat.mul_le_mul_right y hl.le
  have ht : Q p y≤a (p*y) :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<y))) (Nat.le_of_eq (quot p y))
  rw [←quot p (q*y),he,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_trans ht (term_mono (by omega))) (term_mono (by omega))

theorem Prior.back_odd (h : Prior n) (hn : 2*x≤n)
    (hd : d<5*x) (hj : a d=modulus d) (ht : ThreeDistinct d ∨ TwoSpans d)
    (h₂ : ¬2∣d) (h₃ : ¬3∣d) (h₅ : ¬5∣d) (hf : ¬SmallFour d) :
    a d≤a (2*x-1)^2 := by
  rcases ht with ht|ht
  · have hd' : 0<d := by omega
    obtain ⟨p,q,r,y,hp,hq,hr,hl,hu,hy,hc,rfl⟩ := three_without_four hd' ht hf
    have hp' := back_seven hp (Nat.dvd_mul_right p (q*(r*y))) h₂ h₃ h₅
    rw [hj]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hy)))
      (h.back_three hp hq hr hp' hl hu hy hc hd hn)
  exact back_two ht hd h₂ h₃ h₅

end A211384Rounding
#print axioms A211384Rounding.back_seven
#print axioms A211384Rounding.back_two
#print axioms A211384Rounding.Prior.back_odd
