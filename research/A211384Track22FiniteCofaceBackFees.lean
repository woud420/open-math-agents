import A211384Track22FiniteCofaceBackOddSix
import A211384Track22CofaceReflectHalf
import A211384Track22FiniteEqualModulus

/-!
# Pairing binary quotients below two fifths of the nearby reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem back_remove (hi : Removed 2 d i) (hd : 0<d)
    (h₃ : ¬3∣2*d) (h₅ : ¬5∣2*d) : 0< i ∧ 7*i≤d := by
  obtain ⟨r,hr,ho,rfl⟩ := hi
  have hv := back_odd_prime hr (by have := hr.large;omega)
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right r i) 2) h₃ h₅
  exact ⟨Nat.pos_of_mul_pos_left hd,Nat.mul_le_mul_right i hv⟩

theorem Prior.reflect_pair (h : Prior n) (hn : 2*x≤n) (hd : 0<d)
    (h₃ : ¬3∣2*d) (h₅ : ¬5∣2*d) (hl : 2*d<5*x)
    (hi : Removed 2 d i) (hj : Removed 2 d j) (hh : j< i) :
    Q 2 i*Q 2 j*a j≤a (2*x-1) := by
  obtain ⟨q,r,y,hq,hr,hq',hr',hy,hj',hi',he⟩ := hj.common hi hd hh
  have hq₀ : 7≤q := back_odd_prime hq (by have := hq.large;omega)
    (Nat.dvd_mul_left_of_dvd (show q∣d by rw [he,hj',Nat.mul_assoc];exact Nat.dvd_mul_right ..) 2) h₃ h₅
  have ht : q<r := Nat.lt_of_mul_lt_mul_right (by rwa [←hj',←hi'] : q*y<r*y)
  have ho := odd_prime_not_even hr (by omega)
  have hw : r≠9 := by rintro rfl;have := hr.factors 3 (by decide);omega
  have hv : d=q*(r*y) := by rw [he,hj',Nat.mul_assoc,Nat.mul_comm y]
  have ha := h.back_stack hn hy hq₀ (by omega : 11≤r) ht (by rwa [←hv])
  rw [←hj',←hi'] at ha
  apply Nat.le_of_mul_le_mul_right _ (positive (back_remove hi hd h₃ h₅).1)
  rw [Nat.mul_assoc (Q 2 i),quot,Nat.mul_comm (Q 2 i),Nat.mul_assoc,quot]
  exact ha

theorem Prior.reflect_short (h : Prior n) (hn : 2*x≤n) (hd : 0<d)
    (h₃ : ¬3∣2*d) (h₅ : ¬5∣2*d) (hl : 2*d<5*x)
    (ho : l.Pairwise (· > ·)) (hi : ∀ i∈l,Removed 2 d i) (hc : l.length≤2) :
    fee 2 l≤a (2*x-1) := by
  match l with
  | [] => exact positive (by omega)
  | [i] =>
    have hw := back_remove (hi i (by simp)) hd h₃ h₅
    rw [fee_cons,fee_nil,Nat.mul_one]
    exact le_trans (Nat.le_mul_of_pos_right _ (positive hw.1))
      (by rw [quot];exact term_mono (by omega))
  | i::j::l =>
    obtain rfl : l=[] := by simpa using hc
    have hj := hi j (by simp)
    rw [fee_cons,fee_cons,fee_nil,Nat.mul_one]
    exact le_trans (Nat.le_mul_of_pos_right _ (positive (back_remove hj hd h₃ h₅).1))
      (h.reflect_pair hn hd h₃ h₅ hl (hi i (by simp)) hj ((List.pairwise_cons.mp ho).1 _ (by simp)))

end A211384Rounding
#print axioms A211384Rounding.back_remove
#print axioms A211384Rounding.Prior.reflect_pair
#print axioms A211384Rounding.Prior.reflect_short
