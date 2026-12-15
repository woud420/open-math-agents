import A211384ProngShort

/-!
# An equal quotient at both ends persists across the half interval
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem constant {p j : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (he : mult 2 (p*j)=mult 2 (p*j+j)) :
    let b := p*j
    let e := b+j
    let v := mult 2 e
    v∣(mult 2 j).gcd (scale p+1) ∧ 2≤v ∧
      v*(a e-a b)=a (p-1) ∧
      ∀ t, b≤t → t≤e → mult 2 t=v := by
  intro b e v
  obtain ⟨hb,ht,_⟩ := half_indices hp₀ hj
  have hf := OMA.A211384.prime_increment p hp₀ hp
  have h₀ := hu.2.2.2.2
  have h₁ := (scale_eq hp hp₀ hu).2
  have h₂ : a (p*(p-1))+a (p-1)=a (p^2-1) := by omega
  have h₃ : a (p*(p-1))=a (p-1)*(a p*scale p) := by
    rw [mul_add,mul_one] at h₁
    omega
  have h₄ := (limits hp hp₀ hu hj h₃).2.2.2 he
  have h₅ : v.Coprime (scale p) := by
    refine Nat.Coprime.of_dvd_left (top_dvd hp hp₀ hu hj) ?_
    rw [Nat.coprime_comm]
    exact Nat.Coprime.of_dvd_left (dvd_mul_left (scale p) (a p)) (by simp)
  have h₆ : a (2*b)=v*a b := by rw [mult_eq 2 b,he]
  have h₇ : a (2*e)=v*a e := mult_eq ..
  have h₈ : a (2*b)+a (p-1)=a (2*e) := by rw [hb,ht];exact h₂
  have h₉ : v*(a e-a b)=a (p-1) := by rw [Nat.mul_sub];omega
  have h₁₀ : p≤b := Nat.le_mul_of_pos_right p (by omega : 0<j)
  have h₁₁ := increasing (show p-1<b by omega)
  refine ⟨h₅.dvd_of_dvd_mul_right h₄,mult_lower (by unfold e;omega) _,h₉,?_⟩
  intro t h h'
  have h₁₂ := increasing.monotone h
  have h₁₃ := increasing.monotone h'
  have h₁₄ := increasing.monotone (Nat.mul_le_mul_left 2 h)
  have h₁₅ := increasing.monotone (Nat.mul_le_mul_left 2 h')
  rw [mult_eq 2 t] at h₁₄ h₁₅
  rcases lt_trichotomy (mult 2 t) v with h₁₆|h₁₆|h₁₆
  · have h₁₇ := Nat.mul_le_mul_right (a t) (show mult 2 t+1≤v by omega)
    rw [add_mul,one_mul] at h₁₇
    have := Nat.mul_le_mul_left v h₁₃
    omega
  · exact h₁₆
  · have h₁₇ := Nat.mul_le_mul_right (a t) (show v+1≤mult 2 t by omega)
    rw [add_mul,one_mul] at h₁₇
    have := Nat.mul_le_mul_left v h₁₂
    omega

#print axioms constant
end A211384Prong
