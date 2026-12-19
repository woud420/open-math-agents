import A211384Track22FiniteRatioFour
import A211384Track22FiniteSpanEven

/-!
# A polynomial weight on the shifted intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem RatioPay.mono (h : RatioPay n d b) (hd : m=d) : RatioPay n m b := by
  rwa [hd]

theorem Prior.ratio_start (h : Prior n) (hr : 3≤r) (hs : 3≤s) (ht : 1<t)
    (hx : 0<x) (hn : v<n) (he : 5*(2*(r*(s*(t*x))))≤6*v)
    (hl : SmallLane r s t k m) (hw : RatioPay n (2*(r*(s*(t*x)))) b) (hh : t<s ∨ t<r) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*b≤a v := by
  have ha : t≤r*(s*x) := by
    rcases hh with hh|hh
    · exact Nat.le_trans (Nat.le_of_lt hh) (Nat.le_trans (Nat.le_mul_of_pos_right _ hx)
        (Nat.le_mul_of_pos_left _ (by omega)))
    exact Nat.le_trans (Nat.le_of_lt hh) (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (by omega) hx))
  have hi := Nat.mul_le_mul (Nat.le_refl 2)
    (Nat.mul_le_mul_right (r*(s*x)) ha)
  rw [show t*(r*(s*x))=r*(s*(t*x)) by ac_rfl] at hi
  have hv := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left x
    (by omega : 0<t)))
  have hu := hw.1 (r*(s*x)) (by
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_mul_mul_comm 2]
    exact Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2≤2*2))
      (Nat.le_mul_of_pos_right _ (by omega : 0<2*(r*(s*x)))))) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (h.small_lane hr hs ht hx hn he hl)

theorem ratio_fifteen (ht : 11≤t) (hx : 0<x) (hn : 3*(t*x)<n)
    (hb : RatioPay n (30*(t*x)) b) : Q 2 (15*x)*b ≤ a (3*(t*x)) := by
  have hh := Nat.mul_le_mul_right x ht
  have h₁ := positive (by omega : 0<15*x)
  by_cases he : 30*(t*x)≤(2*(15*x))^3
  · have hu := hb.1 _ he (by omega)
    apply Nat.le_trans (Nat.mul_le_mul_left _ hu)
    rw [quot]
    exact term_mono (by omega)
  have ht' : 900*x*x<t := by
    apply Nat.lt_of_mul_lt_mul_right (a:=30*x)
    rw [show 900*x*x*(30*x)=(2*(15*x))^3 by ring,show t*(30*x)=30*(t*x) by ring]
    exact Nat.lt_of_not_ge he
  have hv := Nat.mul_le_mul (by omega : 11≤t) (Nat.le_of_lt ht')
  rw [Nat.mul_assoc 900] at hv
  have hk : 3750*x*x≤t*t := by rw [Nat.mul_assoc];omega
  have hu : 30*(t*x)*(30*x)^3≤(2*(3*(t*x)))^3 := by
    have h₁ := Nat.le_mul_of_pos_right x hx
    have h₂ := Nat.le_mul_of_pos_right (3750*x) hx
    have h₃ : 3750*x≤t*t := by omega
    have h₄ := Nat.mul_le_mul_right (216*t*x^3) h₃
    convert h₄ using 1 <;> ring
  have hi := hb.2 _ _ (by omega) hu hn
  rw [Nat.mul_comm]
  apply Nat.le_trans _ hi
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ h₁) (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.RatioPay.mono
#print axioms A211384Rounding.Prior.ratio_start
#print axioms A211384Rounding.ratio_fifteen
