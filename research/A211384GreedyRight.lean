import A211384GreedyCrossing

/-!
# The first possible right-hand crossing at a prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem forward_square {p : ℕ} (hp : p.Prime) (hp₀ : 25≤p)
    (hu : Bad (p^2)) (hmin : ¬Earlier (p^2)) :
    let X := a p
    let P := a (p+1)
    let E := P-X
    let H := scale p
    ∃ z s r, 0<z ∧ 0<r ∧ a (p^2+p)=X*P*z ∧ a (p^2+p)=a (p^2)+X*s ∧
      (a (p-1)*H+1)+s=P*z ∧ E*s=P*r+1 ∧
      (E+1)*(E*H-1)+P*(E*z)=P*r+P*(E*H) ∧
      2≤E ∧ X*s≤cost (p^2) p := by
  have h₀ : p+1∣p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..
  exact right_equations hu hp hp₀ (by nlinarith) (dvd_pow_self _ (by decide)) h₀ hmin
    (scale_eq hp (by omega) hu).2

theorem forward_exact {p : ℕ} (hp : p.Prime) (hp₀ : 25≤p)
    (hu : Bad (p^2)) (hmin : ¬Earlier (p^2)) (he : a (p^2)=a p^2) :
    let X := a p
    let P := a (p+1)
    let E := P-X
    2≤E ∧ P∣E^2-1 ∧
      ∃ j, a (p^2+p)=X*P*(1+j) ∧ X*E+X*P*j≤cost (p^2) p := by
  intro X P E
  obtain ⟨z,s,r,hz,hr,ha,hb,_,hs,_,hE,hc⟩ := forward_square hp hp₀ hu hmin
  change a (p^2+p)=X*P*z at ha
  change a (p^2+p)=a (p^2)+X*s at hb
  change E*s=P*r+1 at hs
  change X*s≤cost (p^2) p at hc
  have h₀ : X+E=P := Nat.add_sub_of_le (increasing (show p<p+1 by omega)).le
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hz
  rw [hj] at ha
  have h₁ : s=E+P*j := by
    apply Nat.eq_of_mul_eq_mul_left (pos p (by omega))
    refine Nat.add_left_cancel (show a (p^2)+X*s=a (p^2)+X*(E+P*j) from ?_)
    rw [←hb,ha,he]
    change X*P*(1+j)=X^2+X*(E+P*j)
    rw [←h₀]
    ring
  have h₂ : P∣E^2-1 := by
    have h₃ := Nat.dvd_sub (dvd_mul_right P r) (dvd_mul_right P (E*j))
    rw [h₁,mul_add,show E*(P*j)=P*(E*j) by ring,←sq] at hs
    rwa [show P*r-P*(E*j)=E^2-1 by omega] at h₃
  refine ⟨hE,h₂,j,ha,?_⟩
  rw [h₁,mul_add,←mul_assoc] at hc
  exact hc

#print axioms forward_square
#print axioms forward_exact
end A211384Greedy
