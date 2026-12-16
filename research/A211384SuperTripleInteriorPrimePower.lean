import A211384SuperTripleInteriorAlmost

/-!
# Summable bounds on the jumps at prime powers
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

theorem power_width (hp : p.Prime) (hd : 3≤p^(k+1)) :
    a (p^(k+1))-a (p^(k+1)-1) ≤ a (p^k) := by
  have hm : M (p^(k+1)) ∣ a (p^k) := by
    apply Finset.lcm_dvd
    intro t ht
    obtain ⟨i,hi,rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).mp ht
    exact term_dvd (pow_dvd_pow _ (by omega : i≤k))
  exact (term_cap hd).trans (Nat.le_of_dvd (apos (pow_pos hp.pos k)) hm)

theorem scaled :
    ∃ C : ℕ, 1≤C ∧ ∀ p k : ℕ, p.Prime → 3≤p^(k+1) →
      p^2*(a (p^(k+1))-a (p^(k+1)-1)) ≤ C*a (p^(k+1)-1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Plateau.multiplier 2 25)
  refine ⟨(3*T+10)^2,by exact Nat.one_le_pow _ _ (by omega),fun p k hp hd => ?_⟩
  have hw := power_width hp hd
  have hx : 0<p^k := pow_pos hp.pos _
  by_cases ht : p≤3*T+10
  · have h₀ : p^k ≤ p^(k+1)-1 := by
      have : p^k < p^(k+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
      omega
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (hw.trans (increasing.monotone h₀))
  have h₀ := hT (p/3) (by omega) (p^k) hx
  have h₁ : 2*(p^k*(p/3))≤p^(k+1)-1 := by
    have hh := Nat.mul_lt_mul_of_pos_left (show 2*(p/3)<p by omega) hx
    rw [mul_left_comm,pow_succ]
    omega
  have h₂ : p^2≤25*(p/3)^2 := by
    rw [show 25=5^2 by decide,←mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  exact ((Nat.mul_le_mul h₂ hw).trans h₀.le).trans
    ((increasing.monotone h₁).trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem prime_power_form (he : IsPrimePow d) : ∃ i : ℕ, d=d.minFac^(i+1) := by
  obtain ⟨p,i,hp,hi,rfl⟩ := (isPrimePow_nat_iff d).mp he
  have h₀ : p^i ≠ 1 := (one_lt_pow₀ hp.one_lt hi.ne').ne'
  have h₁ : (p^i).minFac=p := (Nat.prime_dvd_prime_iff_eq
    (Nat.minFac_prime h₀) hp).mp ((Nat.minFac_prime h₀).dvd_of_dvd_pow (Nat.minFac_dvd _))
  exact ⟨i-1,by rw [h₁,Nat.sub_add_cancel hi]⟩

theorem weight (C : ℕ) (hc : ∀ p k : ℕ, p.Prime → 3≤p^(k+1) →
      p^2*(a (p^(k+1))-a (p^(k+1)-1)) ≤ C*a (p^(k+1)-1))
    (hd : 3≤d) (he : IsPrimePow d) :
    f d-f (d-1) ≤ C*(1/(d.minFac:ℝ)^2) := by
  obtain ⟨k,hk⟩ := prime_power_form he
  have hp := Nat.minFac_prime (show d≠1 by omega)
  have h := hc _ k hp (by rw [←hk];exact hd)
  rw [←hk] at h
  have ha : (0:ℝ)<a (d-1) := by exact_mod_cast apos (show 0<d-1 by omega)
  have hb : (0:ℝ)<a d := by exact_mod_cast apos (show 0<d by omega)
  have hh : (d.minFac:ℝ)^2*((a d:ℝ)-a (d-1)) ≤ C*a (d-1) := by
    rw [←Nat.cast_sub (increasing.monotone (Nat.sub_le d 1))]
    exact_mod_cast h
  have hr := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hr
  unfold f L
  refine hr.trans ?_
  have hp' : (0:ℝ)<d.minFac := by exact_mod_cast hp.pos
  field_simp
  linarith

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.power_width
#print axioms SuperGrowth.Triple.Interior.scaled
#print axioms SuperGrowth.Triple.Interior.prime_power_form
#print axioms SuperGrowth.Triple.Interior.weight
