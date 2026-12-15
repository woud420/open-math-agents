import A211384EdgeSemi

/-!
# Prime obstruction to a half-index quotient of three

Every prime t in (m,2m) forces 2t−1 to be prime. In particular no
prime congruent to two modulo three can lie in this interval.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 1500000

theorem all_twins {m t N : ℕ} (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (ht : mult 2 m=3) (hn : 4*m-2<N) (he : ¬Earlier N)
    (hp : t.Prime) (hl : m<t) (hu : t<2*m) :
    (2*t-1).Prime ∧ t%3≠2 := by
  have h₀ := OMA.A211384.prime_increment t (by omega) hp
  have h₁ := increasing.monotone (show t≤2*m-1 by omega)
  have h₂ := increasing hl
  have h₃ := increasing.monotone (show 2*t≤2*(2*m-1) by omega)
  have h₄ := increasing.monotone (show 2*m≤2*(t-1) by omega)
  rw [mult_eq 2 (2*m-1),hw] at h₃
  rw [mult_eq 2 m,ht] at ha h₄
  have h₅ : mult 2 t=3 := by
    have := prime_multiple hp (by omega)
    have := mult_lower hp.pos 2
    by_contra! h
    have h' := Nat.mul_le_mul_right (a t) (show 6≤ mult 2 t by omega)
    rw [←mult_eq] at h'
    omega
  have h₆ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₇ := increasing (show 2*t-1<2*t by omega)
  rw [mult_eq 2 t,h₅] at h₇
  have h₈ : mult 2 (t-1)=3 := by
    rcases lt_trichotomy (mult 2 (t-1)) 3 with h | h | h
    · have h' := Nat.mul_le_mul_right (a (t-1)) (show mult 2 (t-1)≤2 by omega)
      rw [←mult_eq] at h'
      omega
    · exact h
    have h' := Nat.mul_le_mul_right (a (t-1)) (show 4≤ mult 2 (t-1) by omega)
    rw [←mult_eq] at h'
    have h'' : t-1≤a (t-1) := increasing.id_le _
    omega
  rw [mult_eq 2 (t-1),h₈] at h₆
  have h₉ : a (2*t-1)=3*a (t-1)+1 := by
    by_contra! h
    apply he
    refine ⟨2*t,by omega,by omega,?_,by omega,by omega,?_⟩
    · intro hq
      rcases (Nat.dvd_prime hq).mp (dvd_mul_right 2 t) with h|h <;> omega
    rw [mult_eq 2 t,h₅]
    omega
  have h₁₀ : (2*t-1).Prime := by
    by_contra! h
    apply he
    refine ⟨2*t-1,by omega,by omega,h,by omega,by omega,?_⟩
    rw [show 2*t-1-1=2*(t-1) by omega,mult_eq,h₈,h₉]
  refine ⟨h₁₀,?_⟩
  intro h
  rcases (Nat.dvd_prime h₁₀).mp (show 3∣2*t-1 by omega) with h|h <;> omega

#print axioms all_twins
end A211384Edge
