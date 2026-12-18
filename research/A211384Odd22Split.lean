import A211384Odd22Core

namespace A211384Odd22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

/-- One of the products (p-1)(q-1) and (p-1)(q+1) permits a
factorization by eight leaving at least one odd factor. -/
theorem split (hp : p.Prime) (hq : q.Prime) (hp' : 11≤p) (ho : p≤q) :
    ∃ x y u, 0<x ∧ 0<y ∧ (¬2∣x ∨ ¬2∣y) ∧ (u=q-1 ∨ u=q+1) ∧
      x*y*8=(p-1)*u ∧ x∣p-1 ∧ y∣u ∧
      (x*8=4*(p-1) ∧ y*8=2*u ∨ x*8=2*(p-1) ∧ y*8=4*u) := by
  have ho₁ := hp.eq_two_or_odd
  have ho₂ := hq.eq_two_or_odd
  by_cases hp₄ : 4∣p-1
  · obtain ⟨x,hx⟩ := hp₄
    obtain ⟨u,y,hu,hy,hy'⟩ : ∃ u y, (u=q-1 ∨ u=q+1) ∧ u=2*y ∧ ¬2∣y := by
      by_cases h : 4∣q-1
      · exact ⟨q+1,(q+1)/2,.inr rfl,by omega,by omega⟩
      exact ⟨q-1,(q-1)/2,.inl rfl,by omega,by omega⟩
    refine ⟨x,y,u,by omega,by omega,.inr hy',hu,?_,
      by rw [hx];exact dvd_mul_left ..,by rw [hy];exact dvd_mul_left ..,.inr ⟨by omega,by omega⟩⟩
    rw [hx,hy];ring
  obtain ⟨x,hx⟩ := show 2∣p-1 by omega
  obtain ⟨u,y,hu,hy⟩ : ∃ u y, (u=q-1 ∨ u=q+1) ∧ u=4*y := by
    by_cases h : 4∣q-1
    · exact ⟨q-1,(q-1)/4,.inl rfl,by omega⟩
    exact ⟨q+1,(q+1)/4,.inr rfl,by omega⟩
  refine ⟨x,y,u,by omega,by omega,.inl (by omega),hu,?_,
    by rw [hx];exact dvd_mul_left ..,by rw [hy];exact dvd_mul_left ..,.inl ⟨by omega,by omega⟩⟩
  rw [hx,hy];ring

theorem cover (hp : 11≤p) (ho : p≤q) (hu : u=q-1 ∨ u=q+1) :
    (p-1)*u < p*q := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (show u≤q+1 by omega))
  rw [Nat.sub_mul,one_mul,mul_add,mul_one]
  have := Nat.le_mul_of_pos_right p (show 0<q by omega)
  omega

theorem gain (hp : 11≤p) (ho : p≤q) (hu : u=q-1 ∨ u=q+1)
    (hw : x*8=4*(p-1) ∧ y*8=2*u ∨ x*8=2*(p-1) ∧ y*8=4*u) :
    60*(a (p-1)*a (q-1))≤a (x*8)*a (y*8) := by
  have h₀ := increasing.monotone (by omega : q-1≤u)
  have h₁ := Nat.mul_le_mul_left (a (p-1)) h₀
  apply (Nat.mul_le_mul_left 60 h₁).trans
  have aux (m : ℕ) (hm : 0< m) : 2*a m≤a (2*m) := by
    rw [mult_eq]; exact Nat.mul_le_mul_right _ (mult_lower hm 2)
  rcases hw with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h',show 60*(a (p-1)*a u)=30*a (p-1)*(2*a u) by ring]
    exact Nat.mul_le_mul (thirty (by omega)) (aux _ (by omega))
  rw [h,h',show 60*(a (p-1)*a u)=2*a (p-1)*(30*a u) by ring]
  exact Nat.mul_le_mul (aux _ (by omega)) (thirty (by omega))

theorem prime_bound (hp : p.Prime) (hp' : 11≤p) : 20*a p≤21*a (p-1) := by
  have h := (show 20≤a 10 by decide +kernel).trans (increasing.monotone (by omega : 10≤p-1))
  rw [OMA.A211384.prime_increment _ (by omega) hp]
  omega

theorem pair_bound (hp : p.Prime) (hq : q.Prime) (hp' : 11≤p) (ho : p≤q) :
    3*(a p*a q)*a 8 < 60*(a (p-1)*a (q-1)) := by
  have h₀ := Nat.mul_le_mul (prime_bound hp hp') (prime_bound hq (by omega))
  rw [mul_mul_mul_comm,mul_mul_mul_comm 21] at h₀
  have := Nat.mul_pos (pos _ (by omega : 0<p-1)) (pos _ (by omega : 0<q-1))
  rw [show a 8=18 by decide +kernel]
  omega

end A211384Odd22
#print axioms A211384Odd22.split
#print axioms A211384Odd22.cover
#print axioms A211384Odd22.gain
#print axioms A211384Odd22.pair_bound
