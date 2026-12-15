import A211384GlobalTwenty
import A211384GlobalLink

/-!
# Improved uniform estimates for all forward pairs at a bad index

For d=k−l, a scale r=⌊d/3⌋ suffices in both cases. The induction
using twenty rounds down at each step, so the lower bound involves r+1.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 3000000

private theorem small {s : ℕ} (h : 0<s) (h' : s<20) :
    ∃ C, Scale s C ∧ (s+1)^186≤2^186*C^133 := by
  by_cases h₀ : s<7
  · refine ⟨s,?_,?_⟩
    · intro x hx
      rw [mult_eq]
      exact Nat.mul_le_mul_right _ (mult_lower hx s)
    interval_cases s <;> decide +kernel
  by_cases h₁ : 9≤ s
  · refine ⟨4*(s/3+1),?_,?_⟩
    · intro x hx
      have h₂ := grow hx (s/3-3)
      rw [show s/3-3+3=s/3 by omega,show s/3-3+4=s/3+1 by omega] at h₂
      have h₃ := (Nat.mul_le_mul_left 4 h₂).trans
        (triple (Nat.mul_pos (show 0<s/3 by omega) hx))
      rw [←mul_assoc,←mul_assoc 3] at h₃
      exact h₃.trans (increasing.monotone (Nat.mul_le_mul_right _ (by omega)))
    interval_cases s <;> decide +kernel
  obtain ⟨r,hr⟩ : ∃ r, s=r+3 := ⟨s-3,by omega⟩
  subst s
  refine ⟨r+4,fun _ hx => grow hx r,?_⟩
  have : 4≤r := by omega
  have : r≤5 := by omega
  interval_cases r <;> decide +kernel

theorem scaled_power {s : ℕ} (h : 0<s) :
    ∃ C, Scale s C ∧ (s+1)^186≤2^186*C^133 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h' : s<20
    · exact small h h'
    obtain ⟨C,hC,hs⟩ := ih (s/20) (by omega) (by omega)
    refine ⟨66*C,?_,?_⟩
    · intro x hx
      have h₀ := (Nat.mul_le_mul_left 66 (hC x hx)).trans
        (twenty _ (Nat.mul_pos (show 0<s/20 by omega) hx))
      rw [←mul_assoc,←mul_assoc 20] at h₀
      exact h₀.trans (increasing.monotone (Nat.mul_le_mul_right _ (by omega)))
    apply (Nat.pow_le_pow_left (show s+1≤20*(s/20+1) by omega) 186).trans
    rw [mul_pow,mul_pow 66,mul_left_comm (2^186)]
    exact Nat.mul_le_mul (by decide) hs

theorem scaled_linear {s : ℕ} (h : 60≤ s) : Scale s (3*s+2) := by
  intro x hx
  have h₀ := grow hx (s/20-3)
  rw [show s/20-3+3=s/20 by omega,show s/20-3+4=s/20+1 by omega] at h₀
  have h₁ := (Nat.mul_le_mul_left 66 h₀).trans
    (twenty _ (Nat.mul_pos (show 0<s/20 by omega) hx))
  rw [←mul_assoc,←mul_assoc 20] at h₁
  exact (Nat.mul_le_mul_right _ (by omega : 3*s+2≤66*(s/20+1))).trans
    (h₁.trans (increasing.monotone (Nat.mul_le_mul_right _ (by omega))))

theorem scaled_gap {p q k l n U V s C : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q)
    (hs : 0<s) (hC : Scale s C) (hr : 3*s≤k-l) :
    V+C<U := by
  by_cases h : q<2*p
  · exact half_link hp hpq hu ha hb hn hn' h hC hr
  have h₀ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower hp 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone (le_of_not_gt h))
  have h₁ := hu.2.2.2.2
  have h₂ : 2*V<U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a p)
    rw [←mul_assoc,mul_comm (a p)]
    exact (Nat.mul_le_mul_right V h₀).trans_lt (by omega)
  have h₃ : 4*C≤U := by
    apply Nat.le_of_mul_le_mul_right _ (pos p hp)
    rw [mul_comm U,←ha,hn,mul_assoc]
    apply ((Nat.mul_le_mul_left 4 (hC p hp)).trans (triple (Nat.mul_pos hs hp))).trans
    rw [←mul_assoc]
    exact increasing.monotone (Nat.mul_le_mul_right _ (by omega))
  omega

theorem improved {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q) :
    (k-l)^186<6^186*(U-V)^133 := by
  by_cases h : k-l<3
  · have h₀ : V<U := quotient_gap (d:=0) hp hpq hu ha hb (by simp)
    exact (Nat.pow_lt_pow_left (by omega : k-l<6) (by decide : 186≠0)).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.sub_pos_of_lt h₀) _))
  obtain ⟨C,hC,h₀⟩ := scaled_power (by omega : 0<(k-l)/3)
  have h₁ := scaled_gap hp hpq hu ha hb hn hn' (by omega) hC (by omega)
  apply (Nat.pow_lt_pow_left (by omega : k-l<3*((k-l)/3+1)) (by decide : 186≠0)).trans_le
  rw [mul_pow,show (6:ℕ)=3*2 by decide,mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (h₀.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem improved_linear {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : 180≤k-l) :
    V+(k-l)<U := by
  have h₀ := scaled_linear (show 60≤(k-l)/3 by omega)
  have := scaled_gap hp hpq hu ha hb hn hn' (by omega) h₀ (by omega)
  omega

#print axioms scaled_power
#print axioms improved
#print axioms improved_linear
end A211384Global
