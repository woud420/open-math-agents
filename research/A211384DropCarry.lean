import A211384ProngSharp
import A211384JumpSource

/-!
# What must be supplied by earlier terms at an arbitrary quotient drop
-/
namespace A211384Drop
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

/-- Factors needed by the scaled proper divisors after cancelling the original modulus. -/
def carry (k n : ℕ) := n.properDivisors.lcm (fun d => missing (a (k*d)) (M n))

theorem scaled_dvd {k n t : ℕ} (hk : 0<k) :
    carry k n ∣ t ↔ ∀ d ∈ n.properDivisors, a (k*d) ∣ M n*t := by
  rw [carry,Finset.lcm_dvd_iff]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  exact (lift_iff (pos _ (Nat.mul_pos hk (Nat.pos_of_mem_properDivisors hd)))).symm

theorem at_dilation {k n : ℕ} (hk : 0<k) :
    M n * carry k n ∣ M (k*n) := by
  have h (d : ℕ) (hd : d∈n.properDivisors) : a (k*d)∣M (k*n) := by
    obtain ⟨hv,hl⟩ := Nat.mem_properDivisors.mp hd
    exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_left k hv,Nat.mul_lt_mul_of_pos_left hl hk⟩)
  have h₁ : M n∣M (k*n) := Finset.lcm_dvd (fun d hd =>
    (term_dvd (dvd_mul_left d k)).trans (h d hd))
  obtain ⟨z,hz⟩ := h₁
  rw [hz]
  exact Nat.mul_dvd_mul_left _ ((scaled_dvd hk).mpr (fun d hd => hz ▸ h d hd))

theorem at_step {k n : ℕ} (hk : 0<k) (hn : 3≤n) :
    carry k n ∣ mult k n*(a n/M n) := by
  have h := (at_dilation (n:=n) hk).trans
    (modulus_dvd (show 3≤k*n from hn.trans (Nat.le_mul_of_pos_left _ hk)))
  rw [mult_eq] at h
  apply Nat.dvd_of_mul_dvd_mul_left (modulus_pos hn)
  rwa [mul_left_comm,Nat.mul_div_cancel' (modulus_dvd hn)]

theorem from_cofactors {n b : ℕ} (hn : 0<n)
    (h : ∀ p ∈ n.primeFactors, a (n/p) ∣ b) : M n ∣ b := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨c,hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show c≠1 by rintro rfl;simp_all)
  have heq : n = d*t*p := by rw [hc,ht];ac_rfl
  refine (term_dvd ?_).trans (h p (Nat.mem_primeFactors.mpr
    ⟨hp,heq ▸ dvd_mul_left _ _,hn.ne'⟩))
  rw [heq,Nat.mul_div_cancel _ hp.pos]
  exact dvd_mul_right ..

theorem common {k n g : ℕ} (hk : 0<k) (hn : 3≤n)
    (h : ∀ p ∈ n.primeFactors, g ∣ mult k (n/p)) : g ∣ carry k n := by
  have ht := (scaled_dvd (n:=n) hk).mp (dvd_refl _)
  have hv : g∣M n*carry k n := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    have hf := h p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
    have he := ht (n/p) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hp.one_lt⟩)
    rw [mult_eq] at he
    exact hf.trans ((dvd_mul_right ..).trans he)
  obtain ⟨z,hz⟩ := hv
  have h₀ : 0<g := by
    have := (at_dilation (n:=n) hk).trans
      (modulus_dvd (show 3≤k*n from hn.trans (Nat.le_mul_of_pos_left _ hk)))
    exact Nat.pos_of_dvd_of_pos (Dvd.intro z hz.symm) (Nat.pos_of_dvd_of_pos this
      (pos _ (Nat.mul_pos hk (by omega))))
  have h₁ : M n ∣ z := by
    apply from_cofactors (by omega)
    intro p hp
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have he := ht (n/p) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hr.one_lt⟩)
    rw [mult_eq,hz] at he
    exact Nat.dvd_of_mul_dvd_mul_left h₀ ((Nat.mul_dvd_mul (h p hp) (dvd_refl _)).trans he)
  obtain ⟨y,hy⟩ := h₁
  exact ⟨y,Nat.eq_of_mul_eq_mul_left (modulus_pos hn) (by rw [hz,hy,mul_left_comm])⟩

#print axioms at_step
#print axioms common
end A211384Drop
