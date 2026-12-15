import A211384GreedyRiseBand
import A211384ProngSharp

/-!
# An explicit margin and the special case of a fall to two
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {k d r : ℕ}

theorem rise_margin (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hm : ¬Earlier (k*d))
    (hr : a d=r*M d) (hs : rise k d+2≤2*r) :
    r+1 ≤ (rise k d-r+1)*(M d-1) := by
  have h₀ := multiplier_floor hk hd hc hu he hm hr
  obtain ⟨_,_,_,_,h₁⟩ := first_band hk hd hc hu he hm hr hs
  have h₂ : 1<M d := by
    obtain ⟨p,hp,hp',h⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤d)).mp hc
    have hx := increasing (show 1<p by omega)
    have := (show a 1=1 by decide)
    exact (show 1<a p by omega).trans_le (Nat.le_of_dvd (modulus_pos (by omega))
      (Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hp,h⟩)))
  have h₃ := Nat.le_mul_of_pos_left (M d) (show 0<rise k d-r+1 by omega)
  have h₄ := Nat.le_of_dvd (show 0<(rise k d-r+1)*M d-1 by omega) h₁
  rw [Nat.mul_sub,mul_one]
  omega

theorem at_double_drop (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hm : ¬Earlier (k*d))
    (hv : mult 2 d=2) (hw : 2 < mult 2 (d-1)) :
    2∣d ∧ (a d=M d ∨ 3≤rise k d) := by
  obtain ⟨h₀,h₁⟩ := A211384Prong.sharp_drop (by omega) hv hw
  have h₂ : 3∣a (k*d) := h₀.trans ((modulus_dvd (by omega)).trans (term_dvd (dvd_mul_left ..)))
  have h₃ : 2∣d := by
    by_contra h
    have h₄ := (show 3∣a 2 by decide).trans (term_dvd ((show 2∣d-1 by omega).trans he))
    have := hu.2.2.2.2
    omega
  refine ⟨h₃,?_⟩
  rcases h₁ with h|⟨h,_⟩
  · exact .inl h
  right
  have h₅ := multiplier_floor hk hd hc hu he hm h
  by_contra! hh
  obtain ⟨_,_,_,h₆,_⟩ := first_band hk hd hc hu he hm h (by omega)
  rw [show rise k d=2 by omega] at h₆
  omega

end A211384Greedy
#print axioms A211384Greedy.rise_margin
#print axioms A211384Greedy.at_double_drop
