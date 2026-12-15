import A211384GreedyRiseThreshold

/-!
# The first range of possible rises forces consecutive divisibilities
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {k d r : ℕ}

theorem first_band (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hm : ¬Earlier (k*d))
    (hr : a d=r*M d) (hs : rise k d+2≤2*r) :
    let G := a d-a (d-1)
    let w := rise k d
    G*w=a (d-1)+1 ∧ G*(w+1)=a d+1 ∧
    w∣a (d-1)+1 ∧ w+1∣a d+1 ∧
    w+1∣(w-r+1)*M d-1 := by
  intro G w
  have h₀ := multiplier_floor hk hd hc hu he hm hr
  obtain ⟨z,hz,h⟩ := aligned_inverse hk hd hc hu he hm
  have h₁ := greedy d (by omega)
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : z=1 := by
    by_contra! hh
    have h₄ := Nat.mul_le_mul_right (a (d-1)) (show 2≤z by omega)
    have h₅ := Nat.mul_le_mul_right (M d) hs
    rw [add_mul,mul_assoc,←hr] at h₅
    have h₆ := Nat.mul_le_mul_right (rise k d) h₁
    rw [mul_comm (rise k d)] at h₅
    omega
  rw [h₃,one_mul] at h
  have h₄ : G*w=a (d-1)+1 := h
  have h₅ : G*(w+1)=a d+1 := by rw [mul_add,mul_one,h₄];unfold G;omega
  refine ⟨h₄,h₅,⟨G,by rw [←h₄,mul_comm]⟩,⟨G,by rw [←h₅,mul_comm]⟩,?_⟩
  refine ⟨M d-G,?_⟩
  have h₆ : r≤w := h₀
  have h₇ := Nat.mul_le_mul_right (M d) h₆
  rw [Nat.mul_sub,add_mul,Nat.sub_mul,one_mul,mul_comm (w+1) G,h₅,add_mul,one_mul]
  omega

theorem band_descent (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hr : a d=r*M d)
    (hs : rise k d+2≤2*r)
    (ht : ∀ w, r≤w → w≤rise k d → w∣a (d-1)+1 → w+1∣a d+1 → False) :
    Earlier (k*d) := by
  by_contra hm
  obtain ⟨_,_,h₁,h₂,_⟩ := first_band hk hd hc hu he hm hr hs
  exact ht _ (multiplier_floor hk hd hc hu he hm hr) le_rfl h₁ h₂

end A211384Greedy
#print axioms A211384Greedy.first_band
#print axioms A211384Greedy.band_descent
