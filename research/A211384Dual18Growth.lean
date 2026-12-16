import A211384Dual18First

/-!
# Gcd growth across every nontrivial partition

Each proper nonempty subfamily has lcm quotient at least three
when the full family is minimal at two. Hence the growth of the gcd
across every cut is strictly larger than either side's quotient.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {d p q r x y u v t k : ℕ} {S T U : Finset ℕ}

def scaled (d : ℕ) (S : Finset ℕ) := S.lcm (fun p => a (2*(d/p)))
def ratio (d : ℕ) (S : Finset ℕ) := scaled d S / basis d S

def cross (d : ℕ) (T U : Finset ℕ) :=
  (scaled d T).gcd (scaled d U) / (basis d T).gcd (basis d U)

theorem basis_dvd (d : ℕ) (S : Finset ℕ) : basis d S∣scaled d S :=
  Finset.lcm_dvd (fun p hp => (term_dvd (dvd_mul_left (d/p) 2)).trans (Finset.dvd_lcm hp))

theorem scale_eq (d : ℕ) (S : Finset ℕ) : scaled d S = ratio d S * basis d S :=
  (Nat.div_mul_cancel (basis_dvd d S)).symm

theorem scaled_pos (hs : S ⊆ d.primeFactors) : 0<scaled d S :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    (fun _ hp => (pos _ (Nat.mul_pos (by decide) (row_pos (hs hp)))).ne'))

theorem ratio_pos (hs : S ⊆ d.primeFactors) : 0<ratio d S := by
  have h := scaled_pos hs
  rw [scale_eq] at h
  exact Nat.pos_of_mul_pos_right h

theorem ratio_one (d p : ℕ) : ratio d {p} = mult 2 (d/p) := by
  simp only [ratio,scaled,basis,Finset.lcm_singleton,normalize_eq,mult]

theorem cover_iff (hs : S ⊆ d.primeFactors) (hn : S.Nonempty) :
    Family d t S ↔ ratio d S∣t := by
  have h : (∀ p∈S, a (2*(d/p)) ∣ t * basis d S) ↔ ratio d S∣t := by
    rw [←Finset.lcm_dvd_iff]
    change scaled d S ∣ t * basis d S ↔ _
    rw [scale_eq]
    exact ⟨Nat.dvd_of_mul_dvd_mul_right (basis_pos hs),fun hh => Nat.mul_dvd_mul_right hh _⟩
  exact ⟨fun hf => h.mp hf.cover,fun hh => ⟨hs,hn,h.mpr hh⟩⟩

theorem cross_eq (d : ℕ) (T U : Finset ℕ) :
    (basis d T).gcd (basis d U) * cross d T U = (scaled d T).gcd (scaled d U) :=
  Nat.mul_div_cancel' (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (basis_dvd d T))
    ((Nat.gcd_dvd_right ..).trans (basis_dvd d U)))

theorem cross_balance (ht : T ⊆ d.primeFactors) (hu : U ⊆ d.primeFactors) :
    cross d T U * ratio d (T ∪ U) = ratio d T * ratio d U := by
  have hT := basis_pos ht
  have hU := basis_pos hu
  have h₀ : basis d (T ∪ U) = (basis d T).lcm (basis d U) := Finset.lcm_union
  have h₁ : scaled d (T ∪ U) = (scaled d T).lcm (scaled d U) := Finset.lcm_union
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hT hU)
  calc
    _ = ((basis d T).gcd (basis d U)*cross d T U) *
        (ratio d (T ∪ U)*basis d (T ∪ U)) := by
          rw [h₀,←Nat.gcd_mul_lcm (basis d T) (basis d U)]
          ring
    _ = scaled d T * scaled d U := by rw [cross_eq,←scale_eq,h₁,Nat.gcd_mul_lcm]
    _ = _ := by rw [scale_eq,scale_eq];ring

theorem min_greater (hs : S ⊆ d.primeFactors) (hn : S.Nonempty) (hh : ¬Family d 2 S) :
    3≤ratio d S := by
  have h₀ := ratio_pos hs
  have h₁ := mt (cover_iff hs hn).mpr hh
  by_contra! h₂
  interval_cases ratio d S <;> omega

theorem MinimalFamily.erase (h : MinimalFamily d 2 S) (hc : 1<S.card)
    (hp : p∈S) : 3≤ratio d (S.erase p) :=
  min_greater ((Finset.erase_subset ..).trans h.sub)
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp];omega)) (h.irreducible _ hp)

theorem MinimalFamily.cross_row (h : MinimalFamily d 2 S) (hc : 1<S.card) (hp : p∈S) :
    3*mult 2 (d/p) ≤ 2*cross d {p} (S.erase p) := by
  have h₀ := h.erase hc hp
  have h₁ := cross_balance (Finset.singleton_subset_iff.mpr (h.sub hp))
    ((Finset.erase_subset p S).trans h.sub)
  rw [Finset.singleton_union,Finset.insert_erase hp,ratio_one] at h₁
  have h₂ := Nat.le_of_dvd (by decide : 0<2) ((cover_iff h.sub h.inhabited).mp h.toFamily)
  rw [mul_comm,mul_comm 2]
  exact (Nat.mul_le_mul_left _ h₀).trans (h₁ ▸ Nat.mul_le_mul_left _ h₂)

end A211384Dual18
#print axioms A211384Dual18.MinimalFamily.cross_row
