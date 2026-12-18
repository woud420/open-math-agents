import A211384Track21ThreeCube

/-!
# The quotient variation at consecutive multiples below a pure cube
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem First.cube_gap (h : First p p p)
    (hw : mult p (p-1)< mult p (p*p-1)) :
    mult 2 p<3*((mult p (p*p-1)-mult p (p-1))*(mult p p- mult p (p-1))) ∧
      2^60< mult p p- mult p (p-1) := by
  obtain ⟨hp,hf,hg⟩ := h.cube_floor
  have hn := h.far le_rfl
  have hd := h.cube_gap_divisor
  obtain ⟨ht,hv,hu⟩ := h.cube_order
  have h₀ := A211384Prong.power_modulus h.hp 1
  rw [show p^(1+1)=p*p by ring,pow_one] at h₀
  have h₁ := (greedy _ (by omega : 3≤p*p)).trans h₀
  have h₂ := increasing (by omega : p*p-1<p*p)
  have hx := pos _ h.hp.pos
  have h₃ := Nat.mul_le_mul_right (a p) (by omega : 2≤ mult p p- mult p (p-1))
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hw)
    (by omega : 0<(mult p p- mult p (p-1))*a p - (a (p*p)-a (p*p-1)))) hd
  have h₅ := Nat.mul_lt_mul_of_pos_left
    (show (mult p p- mult p (p-1))*a p - (a (p*p)-a (p*p-1))<
      (mult p p- mult p (p-1))*a p by omega) (Nat.sub_pos_of_lt hw)
  have h₆ := hg.trans_lt (Nat.mul_lt_mul_of_pos_left (h₄.trans_lt h₅) (by decide))
  rw [←mul_assoc (mult p (p*p-1)-_),←mul_assoc 3] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right h₆
  refine ⟨h₇,?_⟩
  by_contra! hh
  have := Nat.mul_le_mul (by omega : mult p (p*p-1)-mult p (p-1)≤2^60) hh
  omega

theorem First.cube_flat (h : First p p p)
    (hw : mult p (p*p-1)=mult p (p-1))
    (hd : k∣p+1) :
    mult p (k*(p-1))=mult p (p-1) ∧
    mult k (p*(p-1))=mult k (p-1) := by
  have hp := h.cube_floor.1
  have hn := h.far le_rfl
  have ho : ¬2∣p := by have := h.hp.eq_two_or_odd;omega
  have hk := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
  have hs : (p+1)*(p-1)=p*p-1 := by
    rw [mul_comm,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have h₀ : k*(p-1)∣p*p-1 := by rw [←hs];exact Nat.mul_dvd_mul_right hd _
  have h₁ := Nat.le_of_dvd (by omega : 0<p*p-1) h₀
  have h₂ := mono_product h.prior h.hp.pos (by omega : 1<p-1) hk (.inl ho)
    (by rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  obtain ⟨m,hm⟩ := h₀
  rw [mul_comm (k*(p-1))] at hm
  have hm₀ := Nat.pos_of_mul_pos_right (by omega : 0< m*(k*(p-1)))
  have ht := lt_of_lt_of_le (by omega : 1<p-1) (Nat.le_mul_of_pos_left _ hk)
  have h₃ := mono_product h.prior h.hp.pos ht hm₀ (.inl ho)
    (by rw [mul_assoc,mul_assoc,←hm];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  rw [←hm,hw] at h₃
  have he := le_antisymm h₃ h₂
  refine ⟨he,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos h.hp.pos (by omega : 0<p-1)))
  rw [←mult_eq,mul_left_comm k p,mult_eq p (k*(p-1)),he,
    mult_eq p (p-1),mul_left_comm (mult k (p-1)),←mult_eq k (p-1)]

theorem First.cube_test (h : First p p p) :
    2^60< mult p p- mult p (p-1) ∨
      ∀ k : ℕ, k∣p+1 → mult p (k*(p-1))=mult p (p-1) ∧
        mult k (p*(p-1))=mult k (p-1) := by
  rcases h.cube_order.1.eq_or_lt with hs|hs
  · exact .inr (fun _ => h.cube_flat hs.symm)
  exact .inl (h.cube_gap hs).2

end A211384Track20
#print axioms A211384Track20.First.cube_gap
#print axioms A211384Track20.First.cube_flat
#print axioms A211384Track20.First.cube_test
