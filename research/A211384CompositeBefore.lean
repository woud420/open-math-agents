import A211384CompositeLongInterval

/-!
# The large jump must occur strictly between q and mp

Suppose m is prime and the exceptional option r=4 is excluded by
m sharing a factor with 6(p−1). The total increment up to mp
is at least of order Y^(3/2), of which the last step costs at most
a(m) X. This also gives a lower bound on the first step after q
in the first unresolved case m=3.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2300000
variable {p q m D : ℕ}

theorem mixed_step_width (hp : p.Prime) (hp₃ : 3≤p) (hq : q.Prime) :
    a (q*p) ≤ a (q*p-1)+a q*a p := by
  have h₀ : (q*p).properDivisors.lcm a ∣ a q*a p := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hdm : p ∣ d*m := hm ▸ dvd_mul_left ..
    rcases hp.dvd_mul.mp hdm with h|h
    · obtain ⟨r,rfl⟩ := h
      have hr : r*m=q := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [←mul_assoc,←hm,Nat.mul_comm]
      rcases (Nat.dvd_prime hq).mp (show r∣q from ⟨m,hr.symm⟩) with h|h
      · rw [h,mul_one]; exact dvd_mul_left ..
      rw [h,mul_comm p q] at hlt
      exact (lt_irrefl _ hlt).elim
    obtain ⟨r,rfl⟩ := h
    have hr : d*r=q := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [mul_left_comm,←hm,Nat.mul_comm]
    have h₂ := term_dvd (show d∣q from ⟨r,hr.symm⟩)
    exact h₂.trans (dvd_mul_right ..)
  have hm : 3≤q*p := hp₃.trans (Nat.le_mul_of_pos_left _ hq.pos)
  rw [recurrence (q*p) (by omega),add_mul,one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..)
    (Nat.le_of_dvd (Nat.mul_pos (pos q hq.pos) (pos _ hp.pos)) h₀)

theorem before_mp (hp : p.Prime) (hp₀ : 101≤p)
    (hq : q.Prime) (hm : q-1=m*(p-1)) (hm' : m.Prime)
    (hmc : ¬ m.Coprime (6*(p-1))) (hs : 48*(a m)^2≤a (p-1))
    (hZ : a q=a p*(4*a (p-1)+1))
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    a (p-1)^3 ≤ 12*(a (m*p-1)-a q)^2 := by
  have h₀ := (long_gap hp hp₀ hq hm hm'.two_le hZ hA hu).resolve_right
    (fun h => hmc h.1)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := pos _ (show 0<p-1 by omega)
  have h₁ := mixed_step_width hp (by omega) hm'
  have h₂ : a (m*p)-a q ≤ a (m*p-1)-a q+a m*a p := by omega
  have h₃ := h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 2))
  apply le_trans h₀
  have h₄ : 12*(a m*a p)^2 ≤ a (p-1)^3 := by
    have h₄ := Nat.mul_le_mul hs (Nat.pow_le_pow_left
      (show a p ≤ 2*a (p-1) by omega) 2)
    nlinarith only [h₄]
  have h₅ : 2*(a m*a p) ≤ a (m*p)-a q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    nlinarith only [h₄,h₀]
  have h₆ := Nat.pow_le_pow_left (show a (m*p)-a q ≤ 2*(a (m*p-1)-a q) by omega) 2
  nlinarith only [h₆]

theorem three_step (hp : p.Prime) (hp₀ : 769≤p)
    (hq : q.Prime) (hm : q=3*p-2)
    (hZ : a q=a p*(4*a (p-1)+1))
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    a (p-1)^3 ≤ 12*(a (q+1)-a q)^2 ∧
    a (p-1)^3 ≤ 12*((q+1).properDivisors.lcm a)^2 := by
  have h₀ : ¬ Nat.Coprime 3 (6*(p-1)) := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    exact not_not.mpr (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _)
  have h₁ := before_mp hp (by omega) hq (show q-1=3*(p-1) by omega)
    Nat.prime_three h₀ (by
      rw [show a 3=4 by decide]
      exact (show 48*4^2≤p-1 by omega).trans (increasing.id_le _)) hZ hA hu
  rw [show 3*p-1=q+1 by omega] at h₁
  refine ⟨h₁,h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))⟩
  have he := recurrence (q+1) (by omega)
  rw [Nat.add_sub_cancel,add_mul,one_mul] at he
  have h₄ := Nat.div_mul_le_self (a q) ((q+1).properDivisors.lcm a)
  omega

end A211384Composite

#print axioms A211384Composite.three_step
