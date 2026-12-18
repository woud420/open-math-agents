import A211384Track20Recover
import A211384Direct25Nine

/-!
# A power of two immediately before a unit step excludes index five
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem not_seven (k : ℕ) : ¬7∣2^k+1 := by
  have h : (2:ℕ)^k%7=2^(k%3)%7 := by
    calc
      _ = (2^(k%3)*(2^3)^(k/3))%7 := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_mod, Nat.pow_mod (2^3), show (2:ℕ)^3%7=1 by decide,one_pow,
          show (1:ℕ)%7=1 by decide,mul_one,Nat.mod_mod]
  have := Nat.mod_lt k (by decide : 0<3)
  interval_cases k%3 <;> norm_num at h <;> omega

theorem exclude_five (hu : a n=a (n-1)+1) (he : a (n-1)=2^k) : ¬5∣n := by
  intro h
  have h₀ := term_dvd h
  rw [hu,he,show a 5=7 by decide] at h₀
  exact not_seven _ h₀

theorem square_index (hp : p.Prime) (hl : 7≤p) (hu : a (p^2+1)=a (p^2)+1)
    (he : a (p^2)=2^k) : 120∣p^2-1 := by
  have h₀ := exclude_five (n:=p^2+1) (by simpa using hu) (k:=k) (by simpa using he)
  have h₁ : ¬2∣p := fun h => Nat.not_prime_of_dvd_of_ne h (by decide) (by omega) hp
  have h₂ : ¬3∣p := fun h => Nat.not_prime_of_dvd_of_ne h (by decide) (by omega) hp
  have h₃ : ¬5∣p := fun h => Nat.not_prime_of_dvd_of_ne h (by decide) (by omega) hp
  have h₄ : ∀ i : Fin 120, ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
      ¬5∣i.val^2+1 → i.val^2%120=1 := by decide +kernel
  have h₅ : ¬5∣(p%120)^2+1 := by
    have := (Nat.mod_modEq p 120).of_dvd (by decide : 5∣120)
    exact fun h => h₀ (((this.pow 2).add_right 1).dvd_iff dvd_rfl |>.mp h)
  have h₆ := h₄ ⟨p%120,Nat.mod_lt _ (by decide)⟩ (by simpa using h₁)
    (fun h => h₂ ((Nat.dvd_mod_iff (by decide : 3∣120)).mp h))
    (fun h => h₃ ((Nat.dvd_mod_iff (by decide : 5∣120)).mp h)) h₅
  have h₇ : p^2%120=1 := by rw [Nat.pow_mod];exact h₆
  omega

end A211384Track20
#print axioms A211384Track20.not_seven
#print axioms A211384Track20.exclude_five
#print axioms A211384Track20.square_index
