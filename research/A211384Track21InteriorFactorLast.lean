import A211384Track21InteriorFactorSmall

/-!
# Both remaining parameters lie inside the term table

For l at least 2500000 the odd multiplier closest to l/2 works in
the five-million comparison. The only possible survivor is 2500001
and this is divisible by seven.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


set_option exponentiation.threshold 3000

theorem wide_prime_table (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) : l.Prime ∧ l+1≤2500000 := by
  have hp := wide_prime h he ht
  refine ⟨hp,?_⟩
  by_contra! hl
  obtain ⟨hu,ho,_⟩ := wide_both h he ht
  have ht' := (wide_tighten h he ht).1
  have hw : 1875500≤q-p := by
    rcases wide_odd_bound h he ht with h₁|h₁
    · by_contra! hh
      have := (Nat.mul_le_mul (show 100000≤5000000-2*(q-p) by omega)
        (by omega : 2500000≤l)).trans_lt h₁
      omega
    omega
  have hl' : 2500004≤l := by
    by_contra! hh
    have hh' : l=2500001 ∨ l=2500003 := by omega
    rcases hh' with rfl|rfl
    · exact Nat.not_prime_of_dvd_of_ne (by decide : 7∣2500001) (by decide) (by decide) hp
    exact Nat.not_prime_of_dvd_of_ne (by decide : 11∣2500003) (by decide) (by decide) hp
  obtain ⟨j,hj,hj',ha,hb⟩ : ∃ j : ℕ, 0< j ∧ ¬2∣j ∧ l≤2*j+1 ∧ 2*j≤l+1 :=
    ⟨2*(l/4)+1,by omega,by omega,by omega,by omega⟩
  apply wide_anchor_clash h he (by omega) ho (by decide : 1<5000010)
    (by omega) (ten_extra hw) hj hj'
  · apply (Nat.mul_le_mul_left l ht').trans
    rw [mul_comm l 2499998,mul_comm j 5000000]
    omega
  rw [Nat.sub_mul,mul_comm l 5000010,mul_comm j 5000000]
  omega

theorem wide_prime_decrease (h : Aligned n p q l V)
    (ht : q-p≤2500000)
    (hc : ¬l.Prime ∨ 2500000≤l ∨ 2499999≤q-p) : Decrease n := by
  by_contra he
  obtain ⟨hp,hl⟩ := wide_prime_table h he ht
  have hw := (wide_tighten h he ht).1
  exact hc.elim (fun hh => hh hp) (by omega)

end A211384Track20
#print axioms A211384Track20.wide_prime_table
#print axioms A211384Track20.wide_prime_decrease
