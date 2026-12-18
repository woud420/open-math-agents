import A211384Track20BitFloor

/-!
# Factoring the two short powers to bound the remainder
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
private def parts : ℕ → List ℕ
  | 7 => [7, 3, 3]
  | 9 => [3, 5, 17]
  | 11 => [31, 3, 11]
  | 13 => [3, 3, 7, 5, 13]
  | 15 => [127, 3, 43]
  | 17 => [3, 5, 17, 257]
  | 19 => [7, 73, 3, 3, 3, 19]
  | 21 => [3, 11, 31, 5, 5, 41]
  | 23 => [23, 89, 3, 683]
  | 25 => [3, 3, 5, 7, 13, 17, 241]
  | 27 => [8191, 3, 2731]
  | 29 => [3, 43, 127, 5, 29, 113]
  | 31 => [7, 31, 151, 3, 3, 11, 331]
  | 33 => [3, 5, 17, 257, 65537]
  | 35 => [131071, 3, 43691]
  | 37 => [3, 3, 3, 7, 19, 73, 5, 13, 37, 109]
  | 39 => [524287, 3, 174763]
  | 41 => [3, 5, 5, 11, 31, 41, 17, 61681]
  | 43 => [7, 7, 127, 337, 3, 3, 43, 5419]
  | 45 => [3, 23, 89, 683, 5, 397, 2113]
  | 47 => [47, 178481, 3, 2796203]
  | 49 => [3, 3, 5, 7, 13, 17, 241, 97, 257, 673]
  | 51 => [31, 601, 1801, 3, 11, 251, 4051]
  | 53 => [3, 2731, 8191, 5, 53, 157, 1613]
  | 55 => [7, 73, 262657, 3, 3, 3, 3, 19, 87211]
  | 59 => [233, 1103, 2089, 3, 59, 3033169]
  | 61 => [3, 3, 7, 11, 31, 151, 331, 5, 5, 13, 41, 61, 1321]
  | 65 => [3, 5, 17, 257, 65537, 641, 6700417]
  | _ => []

private def admissible (j v : ℕ) : Prop := 0<v ∧ v<2048 ∨ v%126≠j ∧ 1<v ∧ v<2600^2 ∧ (v=2089 ∨ v.gcd (Nat.factorial 2600)=1)
private instance (j v : ℕ) : Decidable (admissible j v) := by
  unfold admissible
  infer_instance

private theorem cert : ∀ i : Fin 30, let j := 2*i.val+7
    ¬3∣j → (parts j).prod=(2^((j-1)/2)-1)*(2^((j-1)/2)+1) ∧
    (parts j).all (fun v => decide (admissible j v))=true := by
  decide +kernel

private theorem factor_ok {j : ℕ} (hk : k.Prime) (hl : 2048≤k) (he : k%126=j)
    (l : List ℕ) (h : l.all (fun v => decide (admissible j v))=true) :
    ¬k∣l.prod := by
  induction l with
  | nil => simpa using hk.not_dvd_one
  | cons v l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [List.prod_cons]
    intro hd
    rcases hk.dvd_mul.mp hd with h₀|h₀
    · have h₁ : admissible j v := of_decide_eq_true h.1
      rcases h₁ with h₁|⟨h₁,h₂⟩
      · exact (Nat.le_of_dvd (by omega) h₀).not_gt (by omega)
      · have hp : v.Prime := by
          rcases h₂.2.2 with h₇|h₇
          · rw [h₇]; decide +kernel
          by_contra hh
          have h₃ := Nat.minFac_sq_le_self (by omega : 0<v) hh
          have h₄ : v.minFac≤2600 := by nlinarith [h₂.2.1]
          have h₅ := Nat.minFac_prime (by omega : v≠1)
          have h₆ := Nat.dvd_gcd (Nat.minFac_dvd v) (h₅.dvd_factorial.mpr h₄)
          exact h₅.not_dvd_one (h₇ ▸ h₆)
        rw [←(Nat.prime_dvd_prime_iff_eq hk hp).mp h₀] at h₁
        exact h₁ he
    · exact ih h.2 h₀

theorem remainder_floor {j : ℕ} (hk : k.Prime) (hl : 2048≤k) (hj : 7≤j)
    (ho : j%2=1) (hm : 126∣k-j)
    (ht : k∣2^((j-1)/2)-1 ∨ k∣2^((j-1)/2)+1) : 67≤j := by
  by_contra! h
  let i : Fin 30 := ⟨(j-7)/2,by omega⟩
  have hc := cert i
  dsimp only at hc
  rw [show 2*i.val+7=j by dsimp [i];omega] at hc
  have hv : ¬3∣k := fun h₀ => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).mp h₀
    omega
  specialize hc (by omega)
  apply factor_ok hk hl (by omega : k%126=j) _ hc.2
  rw [hc.1]
  exact hk.dvd_mul.mpr ht

end A211384Track20
#print axioms A211384Track20.remainder_floor
