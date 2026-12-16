import A211384TripleTest

/-!
# Recovery only needs divisibilities at the maximal proper divisors
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384Drop

variable {n h k m R V b j : ℕ}

def LocalTest (n k W : ℕ) : Prop :=
  ∀ q ∈ n.primeFactors, a (k*(n/q)) ∣ W*M n

theorem stripped (hn : 3 ≤ n) (hk : 0 < k) (hc : 0 < V*R) (hb : 0 < b)
    (hl : LocalTest n k (V*R))
    (hd : ∀ q ∈ n.primeFactors, ∃ i : ℕ, a (n/q) ∣ b*missing (mult k (n/q)) (V*R)^i) :
    M n ∣ b := by
  apply (Nat.factorization_le_iff_dvd (modulus_pos hn).ne' hb.ne').mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨q,hq,hs⟩ := at_cofactor hn hp
    obtain ⟨q₀,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have h₁ := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) qd) q₀.pos
    have h₂ := hk.trans_le (mult_lower h₁ k)
    have h₃ := hl q hq
    rw [mult_eq] at h₃
    have h₄ := (Nat.factorization_le_iff_dvd (Nat.mul_pos h₂ (pos _ h₁)).ne'
      (Nat.mul_pos hc (modulus_pos hn)).ne').mpr h₃ p
    rw [Nat.factorization_mul h₂.ne' (pos _ h₁).ne',Finsupp.add_apply,
      Nat.factorization_mul hc.ne' (modulus_pos hn).ne',Finsupp.add_apply,hs] at h₄
    obtain ⟨i,hi⟩ := hd q hq
    rw [←hs]
    exact remove_order hp h₂ hc (Nat.le_of_add_le_add_right h₄) (pos _ h₁) hb hi
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem recover_local (hh : h.Prime) (hd : 3 ≤ h*m) (hk : 0 < k) (hc : 0 < V*R)
    (hl : LocalTest (h*m) k (V*R)) (j : ℕ) :
    M (h*m)=a m*AnyJump.lowerTerms h m k V R j := by
  have hm := Nat.pos_of_mul_pos_left (show 0<h*m by omega)
  apply Nat.dvd_antisymm _ (AnyJump.lower_divides hh hm j)
  apply stripped hd hk hc (Nat.mul_pos (pos _ hm) (AnyJump.lower_pos hh hm j)) hl
  intro q hq
  obtain ⟨hq',hq'',_⟩ := Nat.mem_primeFactors.mp hq
  by_cases he : q=h
  · refine ⟨0,?_⟩
    rw [he,Nat.mul_div_cancel_left m hh.pos,pow_zero,mul_one]
    exact dvd_mul_right ..
  have hq₀ := (hq'.dvd_mul.mp hq'').resolve_left fun h =>
    he ((Nat.prime_dvd_prime_iff_eq hq' hh).mp h)
  rw [Nat.mul_div_assoc h hq₀]
  exact AnyJump.lower_cut hh hm j q (Nat.mem_primeFactors.mpr ⟨hq',hq₀,hm.ne'⟩) he

theorem quotient_local (hh : h.Prime) (hd : 3 ≤ h*m) (hk : 0 < k) (hc : 0 < V*R)
    (hl : LocalTest (h*m) k (V*R)) (ha : a (h*m)=R*M (h*m)) (j : ℕ) :
    mult h m=R*AnyJump.lowerTerms h m k V R j := by
  have hm := Nat.pos_of_mul_pos_left (show 0<h*m by omega)
  apply Nat.eq_of_mul_eq_mul_right (pos m hm)
  rw [←mult_eq h,ha,recover_local hh hd hk hc hl j]
  ring

end Triple

end A211384Short
#print axioms A211384Short.Triple.stripped
#print axioms A211384Short.Triple.recover_local
#print axioms A211384Short.Triple.quotient_local
