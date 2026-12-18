import A211384Track20CofactorSize

/-!
# A prime power previous doubling quotient is bounded by its base term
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
variable {j e b : ℕ}

theorem floor_power (hd : 26≤d) (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (hq : q.Prime) (hl : mult 2 (d-1)=q^b) :
    mult 2 (d-1)≤a (d-1) := by
  have hp' : 7≤p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p≤6 by omega) 2
    omega
  rw [hi] at hs
  obtain ⟨hr',hk,e,j,he,he',he₀,ha,hj,hj',hf,_⟩ :=
    before_square hp (by omega) hi hr hs hu.2.2.2.2
  let w := r^((k-j)/2)
  have h₀ : 2*((k-j)/2)=k-j := by omega
  have h₁ : w^2=r^(k-j) := by unfold w;rw [←pow_mul,mul_comm,h₀]
  have h₂ : j<e := hj.trans_lt (Nat.mod_lt k he)
  have h₃ : 10≤w := by
    have hh := Nat.pow_le_pow_right hr.pos (by
      have hm := Nat.div_add_mod k e
      have h₄ := Nat.mul_le_mul_left e (show 2≤k/e by
        rw [Nat.le_div_iff_mul_le he];omega)
      omega : e≤(k-j)/2)
    rw [←ha] at hh
    have h₅ := (increasing.monotone hp').trans hh
    rw [show a 7=13 by decide] at h₅
    exact (by omega : 10≤r^((k-j)/2))
  have h₄ : r^j<w^2 := by rw [h₁];exact Nat.pow_lt_pow_right hr.one_lt (by omega)
  rw [hl]
  apply split_factor hr hj' hr' hq h₃ h₄
    (dvd_pow_self r (by omega : (k-j)/2≠0))
  rw [←hl,←mult_eq,show (w+1)*(w-1)=w^2-1 by simpa using (Nat.pow_two_sub_pow_two w 1).symm,
    h₁,Nat.mul_sub (r^j),mul_one,←pow_add,Nat.add_sub_of_le (by omega : j≤k),←hs,hf,
    Nat.add_sub_cancel,show 2*(d-1)=p^2-1 by omega]

end A211384Track20
#print axioms A211384Track20.floor_power
