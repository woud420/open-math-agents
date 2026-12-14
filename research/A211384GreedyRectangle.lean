import A211384GreedyRoute

/-!
# The endpoint quotients on the half interval at a prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem exact_start {p : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (ha : a (p^2)=a p^2) :
    a (p*(p-1))=a (p-1)*a p := by
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := increasing (show p*(p-1)<p^2 by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
  have h₂ : (a (p-1)).Coprime (a p) := by rw [h₀];simp
  obtain ⟨b,hb⟩ := h₂.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (p-1) p))
    (term_dvd (dvd_mul_right p (p-1)))
  have h₃ := pos (p*(p-1)) (Nat.mul_pos hp.pos (by omega))
  rw [ha,hb,sq,mul_right_comm] at h₁
  rw [hb] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right h₁
  have h₅ := Nat.pos_of_mul_pos_left h₃
  have h₆ : 0<a (p-1) := pos _ (by omega)
  have h₇ : b=1 := by
    by_contra! h
    have := Nat.mul_le_mul_left (a (p-1)) (by omega : 2≤b)
    omega
  rw [hb,h₇,mul_one]

theorem half_indices {p j : ℕ} (hp₀ : 3≤p) (he : p-1=2*j) :
    2*(p*j)=p*(p-1) ∧ 2*(p*j+j)=p^2-1 ∧ (j+1)*(p-1)=p*j+j := by
  have h₀ : 2*(p*j)=p*(p-1) := by rw [he];ring
  have h₁ : 2*(p*j+j)=p^2-1 := by
    rw [mul_add,h₀,Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_left p (by omega : 0<p)
    omega
  refine ⟨h₀,h₁,?_⟩
  rw [he,show p=2*j+1 by omega];ring

theorem endpoint_factors {p j K : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : p-1=2*j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hk : a (p-1)=K*a j) :
    let u := mult 2 (p*j)
    let v := mult 2 (p*j+j)
    ∃ c d, 0<c ∧ 0<d ∧ a (p*j)=c*a j*a p ∧ a (p*j+j)=d*a (p-1) ∧
      c*u=K ∧ d*v=a p+1 ∧ 2≤v ∧ 2≤u := by
  intro u v
  obtain ⟨h₁,h₂,h₃⟩ := half_indices hp₀ he
  have hj : 0<j := by omega
  have ht := Nat.mul_pos hp.pos hj
  have h₄ := OMA.A211384.prime_increment p hp₀ hp
  have h₅ : (a j).Coprime (a p) :=
    (show (a (p-1)).Coprime (a p) by rw [h₄];simp).of_dvd_left (show a j∣a (p-1) by rw [hk];exact dvd_mul_left ..)
  obtain ⟨c,hc⟩ := h₅.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left j p))
    (term_dvd (dvd_mul_right p j))
  obtain ⟨d,hd⟩ := term_dvd (show p-1∣p*j+j by rw [←h₃];exact dvd_mul_left ..)
  rw [mul_comm _ c,←mul_assoc] at hc
  rw [mul_comm _ d] at hd
  refine ⟨c,d,?_,?_,hc,hd,?_,?_,mult_lower (by omega) _,mult_lower ht _⟩
  · exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (hc ▸ pos _ ht))
  · exact Nat.pos_of_mul_pos_right (hd ▸ pos _ (by omega : 0<p*j+j))
  · apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos _ hj) (pos p hp.pos))
    calc
      _ = u*a (p*j) := by rw [hc];ring
      _ = _ := by rw [←mult_eq 2 (p*j),h₁,exact_start hp hp₀ ha,hk];ring
  apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<p-1))
  have h₆ := hu.2.2.2.2
  rw [ha] at h₆
  calc
    _ = v*a (p*j+j) := by rw [hd];ring
    _ = _ := by rw [←mult_eq 2 (p*j+j),h₂,h₄];rw [h₄] at h₆;nlinarith only [h₆]

#print axioms exact_start
#print axioms endpoint_factors
end A211384Greedy
