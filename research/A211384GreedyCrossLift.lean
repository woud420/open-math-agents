import A211384GreedyFlank

/-!
# A greedy jump along arbitrary divisors of the two indices
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem cross_lift {n x d e : ℕ} (hx : 0<x) (he : 0<e) (hl : e<d)
    (ha : x∣n) (hb : e∣n-1) (hu : Bad n) :
    let X := a x
    let Y := a e
    let Z := a d
    let W := a (d*x)-a (e*x)
    ∃ c w, 0<c ∧ 0<w ∧
      a (e*x)=X*(Y*c) ∧ W=X*w ∧ mult d x=Y*c+w ∧
      missing Z X∣Y*c+w ∧ X*(Y+1)≤a (d*x) := by
  intro X Y Z W
  have h₀ : X.Coprime Y := by
    have h' : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
    exact (h'.of_dvd_left (term_dvd ha)).of_dvd_right (term_dvd hb)
  obtain ⟨c,hc⟩ := h₀.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left x e))
    (term_dvd (dvd_mul_right e x))
  have h₁ : 0<c := Nat.pos_of_mul_pos_left (hc ▸ pos _ (Nat.mul_pos he hx))
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_right hl hx)
  obtain ⟨w,hw⟩ := Nat.dvd_sub (term_dvd (dvd_mul_left x d)) (term_dvd (dvd_mul_left x e))
  have h₃ : 0<w := Nat.pos_of_mul_pos_left (by rw [←hw];omega : 0<a x*w)
  rw [mul_assoc] at hc
  have h₄ : a (d*x)=X*(Y*c+w) := by
    rw [mul_add,←hc];unfold X;omega
  have h₅ : mult d x=Y*c+w := by
    rw [mult_eq,mul_comm] at h₄
    exact Nat.eq_of_mul_eq_mul_left (pos _ hx) h₄
  refine ⟨c,w,h₁,h₃,hc,hw,h₅,?_,?_⟩
  · apply (lift_iff (pos d (by omega))).mp
    rw [←h₄];exact term_dvd (dvd_mul_right ..)
  rw [h₄]
  have := Nat.le_mul_of_pos_right Y h₁
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms cross_lift
end A211384Greedy
