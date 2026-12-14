import A211384GreedyRiseSmall

/-!
# Filtering small inverse multipliers by the 24th term
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem rise_modulus {p : ℕ} (hp : p.Prime) (hp₀ : 6≤p) :
    3∣a (p-1) ∧ 27∣a (p^2-1) := by
  have h₂ : ¬2∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₃ : ¬3∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₀ : ∀ i : Fin 24, ¬2∣i.val → ¬3∣i.val → i.val^2%24=1 := by decide
  have h₁ : p^2%24=1 := by
    rw [Nat.pow_mod]
    exact h₀ ⟨p%24,by omega⟩ (by change ¬2∣p%24;omega) (by change ¬3∣p%24;omega)
  exact ⟨(by decide : 3∣a 2).trans (term_dvd (by omega)),
    (by decide +kernel : 27∣a 24).trans (term_dvd (by omega))⟩

private theorem divisors : ∀ j : Fin 37, 0<j.val →
    ∀ r : Fin j.val, (r.val^2+r.val+1)%j.val=0 →
      j.val=1 ∨ j.val=3 ∨ j.val=7 ∨ j.val=13 ∨ j.val=19 ∨ j.val=21 ∨ j.val=31 := by
  decide +kernel

theorem small_divisors {j e : ℕ} (hj : 0<j) (hj' : j<37) (hd : j∣e^2+e+1) :
    j=1 ∨ j=3 ∨ j=7 ∨ j=13 ∨ j=19 ∨ j=21 ∨ j=31 := by
  apply divisors ⟨j,hj'⟩ hj ⟨e%j,Nat.mod_lt _ hj⟩
  change ((e%j)^2+e%j+1)%j=0
  have h₀ : e%j ≡ e [MOD j] := Nat.mod_mod ..
  exact (((h₀.pow 2).add h₀).add_right 1).trans hd.modEq_zero_nat

private theorem remnants : ∀ y r : Fin 27, 3∣y.val →
    ∀ j ∈ [1,3,7,13,19,21,31], (r.val^2+r.val+1)%27=(j*(y.val+1+r.val))%27 →
      (y.val*(2*y.val+1+j))%27=(y.val*r.val)%27 → j=1 ∧ y.val=0 ∧ 9∣r.val := by
  decide +kernel

theorem small_filter {Y j e : ℕ} (hy : 3∣Y) (hj : 0<j) (hj' : j<37)
    (he : e^2+e+1=j*(Y+1+e))
    (hb : Y*(2*Y+1+j) ≡ Y*e [MOD 27]) : j=1 ∧ 27∣Y ∧ 9∣e := by
  have h₀ := small_divisors hj hj' (show j∣e^2+e+1 by rw [he];exact dvd_mul_right ..)
  have h₁ : j∈[1,3,7,13,19,21,31] := by simpa using h₀
  have h₂ : Y%27 ≡ Y [MOD 27] := Nat.mod_mod ..
  have h₃ : e%27 ≡ e [MOD 27] := Nat.mod_mod ..
  have h₄ : (e%27)^2+e%27+1 ≡ j*(Y%27+1+e%27) [MOD 27] := by
    apply (((h₃.pow 2).add h₃).add_right 1).trans
    rw [he]
    exact (((h₂.add_right 1).add h₃).mul_left j).symm
  have h₅ : Y%27*(2*(Y%27)+1+j) ≡ Y%27*(e%27) [MOD 27] := by
    apply (h₂.mul (((h₂.mul_left 2).add_right 1).add_right j)).trans
    exact hb.trans (h₂.mul h₃).symm
  obtain ⟨h₆,h₇,h₈⟩ := remnants ⟨Y%27,by omega⟩ ⟨e%27,by omega⟩
    (by change 3∣Y%27;omega) j h₁ h₄ h₅
  change Y%27=0 at h₇
  change 9∣e%27 at h₈
  exact ⟨h₆,by omega,by omega⟩

#print axioms small_filter
#print axioms rise_modulus
#print axioms small_divisors
#print axioms remnants
end A211384Greedy
