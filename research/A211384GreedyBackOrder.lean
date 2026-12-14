import A211384GreedyCover

/-!
# Preservation of strict order under backwards rounding
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem up_ge {m x : ℕ} (hm : 0<m) : x≤up m x := by
  have h₀ := Nat.mod_lt (x+(m-1)) hm
  have h₁ := Nat.mod_add_div (x+(m-1)) m
  rw [mul_comm m] at h₁
  unfold up
  omega

theorem missed_low {i x : ℕ} (hi : 4≤ i) (hd : M i∣x)
    (hx : a i < x) : a (i-1)<up (M (i-1)) (x-M i) := by
  have h₀ := Nat.dvd_sub hd (modulus_dvd (by omega : 3≤ i))
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) h₀
  have h₂ := increasing (show i-1 < i by omega)
  exact lt_of_lt_of_le (by omega) (up_ge (modulus_pos (by omega)))

theorem missed_high {i x : ℕ} (hi : 4≤ i) (hd : M i∣x)
    (hx : x<a i) : down (M (i-1)) (x-reserve i)<a (i-1) := by
  have h₀ := Nat.dvd_sub (modulus_dvd (by omega : 3≤ i)) hd
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) h₀
  have h₂ := greedy i (by omega)
  have h₃ : 0<reserve i := by unfold reserve;split <;> omega
  have h₄ := pos _ (by omega : 0 < i-1)
  exact lt_of_le_of_lt (Nat.div_mul_le_self ..) (by omega)

theorem recover_order {n t : ℕ} {I : Bounds} (ht : 25+t<n)
    (hl : M (n-1)∣I.lo-1) (hh : M (n-1)∣I.hi-1) :
    let j := n-1-t
    let J := recover n I t
    M j∣J.lo ∧ M j∣J.hi ∧
      (a (n-1)+1 < I.lo → a j < J.lo) ∧ (I.hi ≤ a (n-1) → J.hi<a j) := by
  induction t with
  | zero =>
    simp only [recover,Nat.sub_zero]
    have h₀ := pos _ (by omega : 0<n-1)
    exact ⟨hl,hh,by omega,by omega⟩
  | succ t ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih (by omega)
    rw [recover,show n-1-(t+1)=n-1-t-1 by omega]
    exact ⟨dvd_mul_left ..,dvd_mul_left ..,
      fun h => missed_low (by omega) h₀ (h₂ h),
      fun h => missed_high (by omega) h₁ (h₃ h)⟩

#print axioms recover_order
end A211384Greedy
