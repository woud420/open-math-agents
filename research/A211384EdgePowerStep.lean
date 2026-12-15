import A211384EdgeCarry
import A211384EdgePower

/-!
# An edge whose half index is a prime power

At m=r^(e+1), each carry is the corresponding quotient at the preceding
power. The odd part of the doubling quotient at 2r^e divides Qᵣ(r^e)
and is coprime to the doubling quotient at m. The estimates hold without
assuming that 2m−1 has a prime factor of any special size.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop A211384Prong
set_option maxHeartbeats 2000000

theorem power_carry {m r e : ℕ} (hm : 3≤ m) (hr : r.Prime) (he : m=r^(e+1))
    (k : ℕ) (hk : 0<k) : carry k m=mult k (r^e) ∧ M m=a (r^e) := by
  have h₀ : r^e ∈ m.properDivisors := by
    rw [he]
    exact Nat.mem_properDivisors.mpr ⟨pow_dvd_pow _ (by omega),
      Nat.pow_lt_pow_right hr.one_lt (by omega)⟩
  have h₁ : M m=a (r^e) := by
    apply Nat.le_antisymm (by rw [he];exact power_modulus hr e)
    exact Nat.le_of_dvd (modulus_pos hm) (Finset.dvd_lcm (f:=a) h₀)
  refine ⟨Nat.dvd_antisymm ?_ ?_,h₁⟩
  · apply (scaled_dvd hk).mpr
    intro d hd
    obtain ⟨hd₀,hd₁⟩ := Nat.mem_properDivisors.mp hd
    rw [he] at hd₀ hd₁
    obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow hr).mp hd₀
    have h₂ : i≤e := by by_contra! hn;rw [show i=e+1 by omega] at h;omega
    rw [h₁,mul_comm (a (r^e)),←mult_eq,h]
    exact term_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h₂))
  have h₂ := (scaled_dvd (n:=m) hk).mp (dvd_refl _) _ h₀
  rw [h₁,mul_comm _ (carry k m),mult_eq] at h₂
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ (pow_pos hr.pos _)) h₂

theorem power_left {m r e : ℕ} (hm : 13≤ m) (hr : r.Prime) (he : m=r^(e+1))
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m)) :
    2*mult 2 (m-1)< mult 2 m ∧ 5≤ mult 2 m ∧ 2*mult 2 (m-1)< mult 2 (r^e) ∧
      a m<2*M (2*m-1)+1 := by
  have h₀ := power_ceiling hm hr he ha hM
  obtain ⟨h₁,h₂⟩ := (half_margin hm ha).resolve_right (by omega)
  have h₃ := mult_lower (show 0< m-1 by omega) 2
  have h₄ := odd_step (show 3≤ m by omega) hM
  rw [(power_carry (by omega) hr he 2 (by decide)).1] at h₄
  have h₅ := Nat.le_of_dvd (show 0< mult 2 (r^e) from
    lt_of_lt_of_le (by decide : 0<2) (mult_lower (pow_pos hr.pos _) _)) h₄
  exact ⟨h₁,by omega,by omega,h₂⟩

theorem power_step {m r e : ℕ} (hm : 13≤ m) (hr : r.Prime) (he : m=r^(e+1))
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m))
    (hv : mult 2 (2*m)=2) :
    let s := r^e
    let T := mult 2 m
    let C := mult 2 s
    let R := mult r s
    let g := C.gcd R
    ∃ J, 0<J ∧ g*T=C ∧ 2*J=mult 2 (2*s) ∧ J∣R/g ∧ J.Coprime T ∧
      g*J*mult r (4*s)=R := by
  intro s T C R g
  obtain ⟨hc,hc'⟩ := power_carry (by omega) hr he 2 (by decide)
  have h₀ := (power_carry (by omega) hr he 4 (by decide)).1
  have h₁ : a m/M m=R := by
    rw [hc',he,pow_succ',mult_eq,Nat.mul_div_cancel _ (pos _ (pow_pos hr.pos _))]
  obtain ⟨J,hj,h₂,h₃,h₄,h₅⟩ := edge_carry hm ha hM hv
  rw [hc,h₁] at h₂ h₄
  rw [hc,h₀] at h₃
  change g*T=C at h₂
  change 2*J*C=mult 4 s at h₃
  have hs : 0<s := pow_pos hr.pos _
  have h₆ : 2*J=mult 2 (2*s) := by
    apply Nat.eq_of_mul_eq_mul_right (pos (2*s) (by omega))
    rw [←mult_eq 2 (2*s),show 2*(2*s)=4*s by omega,mult_eq 4 s,←h₃,
      mult_eq 2 s,←mul_assoc]
  refine ⟨J,hj,h₂,h₆,h₄,h₅,?_⟩
  have h₇ := mult_eq r (4*s)
  have h₈ : 4*m=r*(4*s) := by rw [he,pow_succ',mul_left_comm]
  have h₉ : a m=R*a s := by rw [he,pow_succ'];exact mult_eq ..
  have h₁₀ : a (4*m)=2*T*(R*a s) := by
    rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,mult_eq 2 m,h₉,mul_assoc]
  rw [h₈,h₇,mult_eq 4 s,←h₃,←h₂] at h₁₀
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos
    (show 0<2*T from Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0<2) (mult_lower (by omega) _)))
    (pos _ hs))
  nlinarith only [h₁₀]

#print axioms power_carry
#print axioms power_left
#print axioms power_step
end A211384Edge
