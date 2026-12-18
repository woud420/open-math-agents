import A211384Track20Sides
import A211384Bit19Verified

/-!
# A comparison at distinct primes inside the predecessor of a square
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
open A211384Reflect19.Aligned
variable {j l : ℕ}

theorem side_product (hx : 0<x) (hy : 0<y) (ht : 0<t)
    (he : ¬Cross x y t) :
    a (x*t)*a (y*t) ≤ a (x*y*t)*a t := by
  have h₁ := le_of_not_gt (mt (find_cross hx hy ht) he)
  have h₂ := Nat.mul_le_mul_right (a t) (Nat.mul_le_mul_right (a (y*t)) h₁)
  rwa [←mult_eq x (y*t),mul_right_comm,←mult_eq,←mul_assoc x] at h₂

/-- Split 8 as 4 times 2 according to which of the two neighbours is
divisible by four. The two remaining factors are coprime. -/
theorem eight_split (hp : p.Prime) (hp₀ : 11≤p) :
    ∃ x y, 0<x ∧ 0<y ∧ x.Coprime y ∧ x*y*8=p^2-1 ∧
      x∣p-1 ∧ y∣p+1 ∧
      (x*8=4*(p-1) ∧ y*8=2*(p+1) ∨ x*8=2*(p-1) ∧ y*8=4*(p+1)) := by
  have ho := hp.eq_two_or_odd
  have h : (p-1)*(p+1)=p^2-1 := by
    rw [mul_comm]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  rcases (show 4∣p-1 ∨ 4∣p+1 by omega) with ⟨x,hx⟩|⟨y,hy⟩
  · obtain ⟨y,hy⟩ := show 2∣p+1 by omega
    refine ⟨x,y,by omega,by omega,?_,?_,by rw [hx];exact dvd_mul_left ..,
      by rw [hy];exact dvd_mul_left ..,.inr ⟨by omega,by omega⟩⟩
    · rw [show y=2*x+1 by omega]
      simp
    rw [←h,hx,hy]
    ring
  obtain ⟨x,hx⟩ := show 2∣p-1 by omega
  refine ⟨x,y,by omega,by omega,?_,?_,by rw [hx];exact dvd_mul_left ..,
    by rw [hy];exact dvd_mul_left ..,.inl ⟨by omega,by omega⟩⟩
  · exact Nat.Coprime.of_dvd_right (show y∣x+1 by rw [←show 2*y=x+1 by omega];exact dvd_mul_left ..)
      (by simp)
  rw [←h,hx,hy]
  ring

theorem eight_lower (hp₀ : 11≤p)
    (hw : x*8=4*(p-1) ∧ y*8=2*(p+1) ∨ x*8=2*(p-1) ∧ y*8=4*(p+1)) :
    60*(a (p-1)*a p) < a (x*8)*a (y*8) := by
  have hb (t : ℕ) (ht : 0<t) : 2*a t≤a (2*t) := by
    rw [mult_eq 2 t]; exact Nat.mul_le_mul_right _ (mult_lower ht _)
  have h := Nat.mul_lt_mul_of_pos_left (increasing (by omega : p<p+1))
    (pos _ (show 0<p-1 by omega))
  refine (Nat.mul_lt_mul_of_pos_left h (by decide : 0<60)).trans_le ?_
  rcases hw with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂,show 60*(a (p-1)*a (p+1))=30*a (p-1)*(2*a (p+1)) by ring]
    exact Nat.mul_le_mul (thirty (by omega)) (hb _ (by omega))
  rw [h₁,h₂,show 60*(a (p-1)*a (p+1))=2*a (p-1)*(30*a (p+1)) by ring]
  exact Nat.mul_le_mul (hb _ (by omega)) (thirty (by omega))

end A211384Track20
#print axioms A211384Track20.eight_split
#print axioms A211384Track20.eight_lower
