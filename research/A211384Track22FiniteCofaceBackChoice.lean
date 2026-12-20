import A211384Track22FiniteCofaceBackPrice
import A211384Track22FiniteCofaceTrimBinary

/-!
# Restricting the location and support of an earlier large reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def BackFive (x d : Nat) :=
  (d+1=5*x ∨ (d+2=5*x ∧ 3∣x)) ∧ ¬3∣d ∧ ¬5∣d ∧ Nat.gcd d x≤2 ∧
  2*a (d-1)<a d ∧ a d=modulus d ∧ a (2*x-1)^2<a d ∧ a (5*x)≤4*a d ∧
  (SmallFour d ∨ 2∣d ∧ (ThreeDistinct d ∨ TwoSpans d))

theorem back_coprime (he : d+1=5*x ∨ (d+2=5*x ∧ 3∣x)) :
    Nat.gcd d x≤2 := by
  have hn := Nat.gcd_dvd_left d x
  have hx := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right d x) 5
  have hd := Nat.dvd_sub hx hn
  exact Nat.le_trans (Nat.le_of_dvd (by omega : 0<5*x-d) hd) (by omega)

theorem Peak.back_choice (h : Peak 5 5 (2*x)) (hz : 27≤2*x)
    (hs : (test 5 5 (2*x)).oneSided (a (2*x-1)+2))
    (hf : (test 5 5 (2*x)).fits (a (2*x-1)+2))
    (hh : a (2*x-1)<2*(slots 5 5 (2*x)+1))
    (hm : 2≤multiplier (5*x)) (hb : 56*faceTrim 5 (2*x) x≤G 5 2 x*a x) :
    x%3≠2 ∧ ∃ d, BackFive x d := by
  obtain ⟨hy,ha⟩ := h.back_equal hz hs hf hh
  have he := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hc := (trim_price (by decide : 0<5) (by decide : 0<2) (by omega : 0<x) he).mpr hb
  obtain ⟨hu,d,hd,h₃,h₅,hj,hr,hl,ht⟩ := h.before.tall_five (by omega) (by omega) ha hm hc
  refine ⟨hu,d,hd,h₃,h₅,back_coprime hd,hj,hr,by omega,hl,?_⟩
  by_cases hv : SmallFour d
  · exact .inl hv
  refine .inr ⟨?_,ht⟩
  by_contra hi
  have hh' := h.before.back_odd (by omega : 2*x≤5*5*(2*x)) (by omega) hr ht hi h₃ h₅ hv
  omega

end A211384Rounding
#print axioms A211384Rounding.back_coprime
#print axioms A211384Rounding.Peak.back_choice
