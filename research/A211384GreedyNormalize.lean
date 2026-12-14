import A211384GreedyMissing

/-!
# Normalize a bad prime square and the missing factor at its half index
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem normalize {p : ℕ} (hp : p.Prime) (h₃ : 3≤p) (hu : Bad (p^2)) :
    ∃ H : ℕ, 0<H ∧ a (p^2-1)=a (p-1)*(a p*H+1) := by
  have h₀ := OMA.A211384.prime_increment p h₃ hp
  obtain ⟨V,hv⟩ := term_dvd (show p-1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_left ..)
  have h₁ := increasing (show p-1<p^2-1 by have : p<p^2 := by nlinarith
                                           omega)
  have h₂ : 1<V := Nat.lt_of_mul_lt_mul_left (show a (p-1)*1<a (p-1)*V by omega)
  have h₄ := term_dvd (show p∣p^2 from dvd_pow_self _ (by decide))
  rw [hu.2.2.2.2,hv] at h₄
  have h₅ := dvd_mul_right (a p) V
  rw [h₀,add_mul,one_mul] at h₅
  rw [h₀] at h₄
  have h₆ := Nat.dvd_sub h₅ h₄
  rw [Nat.add_sub_add_left,←h₀] at h₆
  obtain ⟨H,hH⟩ := h₆
  have hH₀ := Nat.pos_of_mul_pos_left (show 0<a p*H by omega)
  exact ⟨H,hH₀,by rw [hv,←hH, Nat.sub_add_cancel (by omega)]⟩

theorem missing_factor {p q H : ℕ} (hq : 3≤q) (he : p+1=2*q)
    (hv : a (p^2-1)=a (p-1)*(a p*H+1)) :
    let r := missing (a q) (a (p-1))
    0<r ∧ a q∣r*a (p-1) ∧ r∣a p*H+1 ∧ H.Coprime r := by
  intro r
  have he₀ := pos q (by omega)
  have h₀ : a q∣a (p^2-1) := term_dvd (by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,he]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [hv] at h₀
  have h₁ : r∣a p*H+1 := (lift_iff he₀).mp h₀
  refine ⟨missing_pos _ he₀,by rw [mul_comm];exact (lift_iff he₀).mpr dvd_rfl,h₁,?_⟩
  apply Nat.Coprime.of_dvd_right h₁
  simp

#print axioms normalize
#print axioms missing_factor
end A211384Greedy
