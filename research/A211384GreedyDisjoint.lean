import A211384GreedyRepeat
import A211384GreedySpacing

/-!
# Descent using two independent intervals of term differences
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {n i j t b S R G X Y : ℕ}

/-- A common factor of the two differences need not come from index divisibility. -/
theorem scaled_repeat (hs : X∣S) (hr : X∣R) (hs' : Y∣S-1)
    (hr' : Y∣R-G) (hs₀ : 0<S) (hg : G ≤ R) :
    X*Y ∣ G*S-R := by
  have hc : X.Coprime Y := by
    have h : S.Coprime (S-1) := by
      have h' : (S-1+1).Coprime (S-1) := by simp
      rwa [Nat.sub_add_cancel hs₀] at h'
    exact (h.of_dvd_left hs).of_dvd_right hs'
  refine hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (dvd_mul_of_dvd_right hs _) hr) ?_
  have h₀ := Nat.dvd_sub (dvd_mul_of_dvd_right hs' G) hr'
  rw [Nat.mul_sub,mul_one,Nat.sub_sub_sub_cancel_right hg] at h₀
  exact h₀

theorem disjoint_descent (hu : Bad n) (hi : i < n) (hj : 26 ≤ j)
    (hl : j<n) (ht : j ≤ t) (hc : ¬j.Prime)
    (h₀ : X∣a n-a i) (h₁ : X∣a t-a (j-1))
    (h₂ : Y∣a (n-1)-a i) (h₃ : Y∣a t-a j)
    (hr : a t-a (j-1)<2*(a n-a i))
    (hb : M j*(a n-a i)<X*Y+(a t-a (j-1))) :
    Bad j ∧ Earlier n := by
  let S := a n-a i
  let R := a t-a (j-1)
  let G := a j-a (j-1)
  have h₄ := increasing hi
  have h₅ := increasing (show j-1<j by omega)
  have h₆ := increasing.monotone ht
  have h₇ := hu.2.2.2.2
  have h₈ : G=1 := by
    have hm : G ≤ M j := greedy j (by omega)
    have hs : 0<S := by unfold S;omega
    have hg : G ≤ R := by unfold G R;omega
    by_contra! h
    have h' : 2 ≤ G := by unfold G at *;omega
    have h'' : R < G*S := hr.trans_le (Nat.mul_le_mul_right _ h')
    have hdiv := scaled_repeat h₀ h₁ (Y:=Y) (G:=G)
      (by rwa [show a n-a i-1=a (n-1)-a i by omega])
      (by rwa [show a t-a (j-1)-G=a t-a j by unfold G;omega]) hs hg
    have h₉ : X*Y ≤ G*S-R := Nat.le_of_dvd (Nat.sub_pos_of_lt h'') hdiv
    have := Nat.mul_le_mul_right S hm
    change M j*S<X*Y+R at hb
    omega
  have hbad : Bad j := ⟨by omega,hc,by omega,by omega,by unfold G at h₈;omega⟩
  exact ⟨hbad,j,hl,hbad⟩

end A211384Greedy
#print axioms A211384Greedy.scaled_repeat
#print axioms A211384Greedy.disjoint_descent
