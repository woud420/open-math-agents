import A211384ScalePair

/-!
# Three multiples across the preceding rectangle

Let p be an odd prime, d+1<p, and U=a(dp)/a(p). If
U(a(d)−a(d−1))≤a(d) and the step at d is at least two,
then U(a(p)−a(d))≥3a(d). Consequently the step from
a(d) to a(p) is at least three times the step at d.
The argument does not assume a unit step at dp.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p : ℕ}

private theorem third {K Y G X Z A B U : ℕ}
    (h₀ : Y+G=K) (h₁ : Z+1=X) (h₂ : 2≤G) (h₃ : 2≤U)
    (h₄ : U*G≤K) (h₅ : A<B) (h₆ : K≤B*(Z-K))
    (h₇ : B*(Z-K)+K≤U*(X-K)) (h₈ : K∣B*(Z-K))
    (h₉ : 2*Y≤A*(X-Y)) : 3*K≤U*(X-K) := by
  by_contra! h
  have h₁₀ : B*(Z-K)=K := by
    apply le_antisymm _ h₆
    by_contra! hh
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub h₈ dvd_rfl)
    omega
  have h₁₁ : 2*G≤X-K := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<U)
    rw [mul_left_comm]
    omega
  have h₁₂ : X-Y≤2*(Z-K) := by omega
  have h₁₃ := Nat.mul_le_mul_left B h₁₂
  rw [mul_left_comm,h₁₀] at h₁₃
  have h₁₄ := Nat.mul_le_mul_right (X-Y) h₅
  rw [Nat.succ_mul] at h₁₄
  omega

theorem three_multiples (hd : 3≤d) (hp : 3≤p) (hp' : p.Prime) (hl : d+1<p)
    (hh : 2≤a d-a (d-1)) (hg : mult d p*(a d-a (d-1))≤a d) :
    3*a d≤mult d p*(a p-a d) ∧ 3*(a d-a (d-1))≤a p-a d := by
  have h₀ := mult_lower hp'.pos d
  have h₁ := increasing (show d-1<d by omega)
  have h₂ := (Nat.mul_le_mul_left (mult d p) hh).trans hg
  rw [mul_two] at h₂
  have h₃ := product_step (by omega : 2≤d) hp hp' (by omega) (by omega)
  have h₄ := predecessor_order (by omega : 2≤d) (by omega : d≤p)
  have h₅ := Nat.mul_le_mul_right (a d-a (d-1)) (show 2≤mult d p by omega)
  have h₆ : mult (d-1) p<a (d-1) := by omega
  obtain ⟨h₇,h₈,_,h₉⟩ := two_multiples (by omega : 2≤d) hp hp' hl (by omega)
  obtain ⟨h₁₀,h₁₁,_,_⟩ := two_multiples (by omega : 2≤d-1) hp hp' (by omega) h₆
  have h₁₂ := third (Nat.add_sub_of_le h₁.le)
    (OMA.A211384.prime_increment p hp hp').symm hh (by omega) hg h₄ h₇ h₈ h₉ (by omega)
  refine ⟨h₁₂, Nat.le_of_mul_le_mul_left ?_ (by omega : 0<mult d p)⟩
  rw [mul_left_comm]
  omega

theorem three_descent (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d+1<p)
    (hg : mult d p*(a d-a (d-1))≤a d)
    (hs : mult d p*(a p-a d)<3*a d ∨ a p-a d<3*(a d-a (d-1))) :
    Bad d ∧ Earlier (d*p) := by
  have h₀ := increasing (by omega : d-1<d)
  have h₁ : a d=a (d-1)+1 := by
    by_contra! h
    have := three_multiples (by omega) hp hp' hl (by omega) hg
    omega
  have h₂ : Bad d := ⟨by omega,hc,by omega,by omega,h₁⟩
  have h₃ : d<d*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
  exact ⟨h₂,d,h₃,h₂⟩

end A211384Global
#print axioms A211384Global.three_multiples
#print axioms A211384Global.three_descent
