import A211384Bit19Squares
import A211384Edge18InteriorPair

/-!
# Any interior multiple determines both ratios at a drop
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Universal.Budget

theorem middle (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (hl : n<x) (hu : x<2*n) (hd : M n∣a x) :
    a n=2*M n ∧ a x=3*M n ∧ mult 2 (n-1)=3 := by
  obtain ⟨g,h|h,_⟩ := drop_two hn hv hw
  all_goals
    obtain ⟨k,hk⟩ := hd
    have h₁ := increasing hl
    have h₂ := increasing hu
    rw [mult_eq 2 n,hv] at h₂
    rw [hk,h] at h₁ h₂
  · have h₃ : 1<k := Nat.lt_of_mul_lt_mul_left (by rwa [mul_one])
    have h₄ : k<2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm _ 2])
    omega
  have h₃ : 2<k := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm _ 2])
  have h₄ : k<4 := Nat.lt_of_mul_lt_mul_left (a:=M n) (by rw [mul_comm _ 4];omega)
  refine ⟨h,by rw [hk,show k=3 by omega,mul_comm],?_⟩
  have h₅ := increasing (show 2*(n-1)<2*n by omega)
  rw [mult_eq 2 (n-1),mult_eq 2 n,hv,h] at h₅
  have h₆ : M n ≤ a (n-1) := by
    by_contra! he
    have hv' : a n=M n := by
      rw [show a n=(a (n-1)/M n+1)*M n from ?_,Nat.div_eq_of_lt he,zero_add,one_mul]
      exact recurrence _ (by omega)
    have := pos n (by omega)
    omega
  by_contra! hf
  have := Nat.mul_le_mul (show 4≤ mult 2 (n-1) by omega) h₆
  omega

theorem inside (h : TwoBases p q m) (hd : 8≤p*q*m) (hv : mult 2 (p*q*m)=2)
    (hw : 2< mult 2 (p*q*m-1)) (hx : p<x) (hx' : x<2*p)
    (ho : a (p*m)∣a (x*m)) :
    a (p*q*m)=2*M (p*q*m) ∧ a (x*q*m)=3*M (p*q*m) ∧ mult 2 (p*q*m-1)=3 := by
  have hn : 0<q*m := Nat.mul_pos h.2.1.pos h.2.2.1
  apply middle hd hv hw
  · rw [mul_assoc,mul_assoc];exact Nat.mul_lt_mul_of_pos_right hx hn
  · rw [mul_assoc,mul_assoc p,←mul_assoc 2];exact Nat.mul_lt_mul_of_pos_right hx' hn
  rw [h.exact_lcm]
  apply Nat.lcm_dvd
  · apply ho.trans
    apply term_dvd
    rw [mul_right_comm]
    exact dvd_mul_right ..
  apply term_dvd
  rw [mul_assoc]
  exact dvd_mul_left ..

theorem other_top (h : TwoBases p q m) (he : a (x*q*m)=3*M (p*q*m))
    (hr : a (x*m)=(3*r)*a (p*m)) : r∣top q p m := by
  have hd := term_dvd (show x*m∣x*q*m by rw [mul_right_comm];exact dvd_mul_right ..)
  have he' := top_eq (p:=q) (q:=p) (z:=m) (by
    refine ⟨h.2.1,h.1,h.2.2.1,?_⟩
    intro t ht hd
    exact (h.2.2.2 t ht hd).symm)
  rw [mul_comm q p] at he'
  rw [he,hr,he',←mul_assoc] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    (Nat.dvd_of_mul_dvd_mul_right (pos _ (Nat.mul_pos h.1.pos h.2.2.1)) hd)

end A211384Bit19
#print axioms A211384Bit19.middle
#print axioms A211384Bit19.inside
#print axioms A211384Bit19.other_top
