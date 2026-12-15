import A211384AdjacentReverse

/-!
# The only close reverse exception is the exact square
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem reverse_square {p q n U k l : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a q*U) (hb : a (n-1)=a p*(U+1))
    (hn : n=k*q) (hn' : n-1=l*p) (he : a q=a p+1) :
    q=p+1 ∧ U=a q ∧ a n=a q^2 ∧ k=q ∧ l=k+1 := by
  have h₀ : q=p+1 := by
    by_contra! h
    have := increasing (show p<p+1 by omega)
    have := increasing (show p+1<q by omega)
    omega
  have h₁ := hu.2.2.2.2
  have h₂ : U=a q := by rw [he,add_mul,one_mul] at ha;rw [mul_add,mul_one] at hb;omega
  have h₃ : a n=a q^2 := by rw [ha,h₂,sq]
  have hk₀ : 2≤k := by
    by_contra! h
    have := increasing.monotone (show n≤q by
      rw [hn];simpa using Nat.mul_le_mul_right q (show k≤1 by omega))
    have : q≤a q := increasing.id_le q
    nlinarith
  have hd : p∣k-1 := by
    have h₄ := Nat.dvd_sub (show p∣n-1 by rw [hn'];exact dvd_mul_left ..) (dvd_mul_left p k)
    rw [hn,h₀,mul_add,mul_one,Nat.sub_right_comm,Nat.add_sub_cancel_left] at h₄
    exact h₄
  have h₅ := Nat.le_of_dvd (by omega : 0<k-1) hd
  have h₆ : k≤q := by
    have hcop : (a p).Coprime (a q) := by rw [he];simp
    have hx := Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)))
      (hcop.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
    have h₇ := increasing (Nat.mul_lt_mul_of_pos_right hpq (by omega : 0<q))
    obtain ⟨z,hz⟩ := term_dvd (dvd_mul_left q q)
    rw [mul_comm (a q) z] at hz
    have h₈ : a p<z := Nat.lt_of_mul_lt_mul_right ((hx.trans_lt h₇).trans_eq hz)
    by_contra! h
    have h₉ := increasing (show q*q<n by rw [hn];exact Nat.mul_lt_mul_of_pos_right h (by omega))
    rw [hz,h₃,sq] at h₉
    have := Nat.lt_of_mul_lt_mul_right h₉
    omega
  have h₇ : k=q := by omega
  have h₈ : l=k+1 := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<p)
    rw [←hn',hn,h₀,mul_add,mul_one,add_mul,one_mul]
    omega
  exact ⟨h₀,h₂,h₃,h₇,h₈⟩

#print axioms reverse_square
end A211384Adjacent
