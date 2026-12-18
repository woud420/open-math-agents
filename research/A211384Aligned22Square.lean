import A211384Aligned22Lower

/-!
# Neither of the adjacent terms can be a square of a prime
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem upper_prime_exponent (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) (hk : k.Prime) : V+1=r ∧ 3∣k-1 ∧ a p=r^(k-1) := by
  obtain ⟨j,d,hj,hd,hd',hv,hp,hk'⟩ := h.power_third hr hs
  have hj' : j=1 := ((Nat.dvd_prime hk).mp (show j∣k from ⟨_,hk'⟩)).resolve_right (by
    intro hz;have := Nat.mul_le_mul_left j (show 4≤d+1 by omega);omega)
  rw [hj',one_mul] at hk'
  rw [hj',pow_one] at hv
  exact ⟨hv,by omega,by rw [hk',Nat.add_sub_cancel,←hv,hp]⟩

theorem lower_prime_exponent (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) (hk : k.Prime) : V=r ∧ 2∣k-1 ∧ a q=r^(k-1) := by
  obtain ⟨i,j,hi,hj,hq,hv,hk',_,_,hd⟩ := h.lower_power hr hs
  have hj' : j=1 := ((Nat.dvd_prime hk).mp (show j∣k by
    rw [hk'];exact dvd_add ((dvd_mul_left ..).trans hd) dvd_rfl)).resolve_right (by omega)
  rw [hj'] at hk' hd
  rw [hj',pow_one] at hv
  exact ⟨hv,by omega,by rw [hk',Nat.add_sub_cancel,hq]⟩

theorem upper_exponent (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) : 4≤k ∧ ∃ d, d∣k ∧ 4≤d ∧ 3∣d-1 := by
  obtain ⟨j,d,hj,hd,hd',_,_,hk⟩ := h.power_third hr hs
  have := Nat.le_mul_of_pos_left (d+1) hj
  exact ⟨by omega,d+1,by rw [hk];exact dvd_mul_left ..,by omega,by omega⟩

theorem lower_exponent (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) : 3≤k ∧ ∃ d, d∣k ∧ 3≤d ∧ ¬2∣d := by
  obtain ⟨i,j,hi,hj,_,_,hk,_,_,⟨u,hu⟩⟩ := h.lower_power hr hs
  have hu' : 0<u := Nat.pos_of_mul_pos_left (by rwa [←hu] : 0<2*j*u)
  have h₀ := Nat.le_mul_of_pos_left (2*u+1) hj
  have h₁ : k=j*(2*u+1) := by rw [hk,hu];ring
  exact ⟨by omega,2*u+1,by rw [h₁];exact dvd_mul_left ..,by omega,by omega⟩

theorem no_adjacent_squares (h : Aligned n p q l V) (hr : r.Prime) :
    a n≠r^2 ∧ a (n-1)≠r^2 := by
  exact ⟨fun hh => by have := (h.upper_exponent hr hh).1;omega,
    fun hh => by have := (h.lower_exponent hr hh).1;omega⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.upper_prime_exponent
#print axioms A211384Reflect19.Aligned.lower_prime_exponent
#print axioms A211384Reflect19.Aligned.upper_exponent
#print axioms A211384Reflect19.Aligned.lower_exponent
#print axioms A211384Reflect19.Aligned.no_adjacent_squares
