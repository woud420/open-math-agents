import A211384Aligned24Force
import A211384Direct20Align

/-!
# Certificates for a chain of forced intermediate widths
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

def Checks (D x : ℕ) : List ℕ → Prop
  | [] => 3≤x ∧ x≤14 ∧ x∣D
  | y::ys => 0<y ∧ y<x ∧ x≤2500000 ∧ y∣D ∧ table5 x≤2*table5 y ∧ Checks D y ys

instance checks_decidable (D x : ℕ) : (ys : List ℕ) → Decidable (Checks D x ys)
  | [] => by unfold Checks;infer_instance
  | y::ys => by
    haveI := checks_decidable D y ys
    rw [Checks];infer_instance

/-- A short certificate for a chain of widths ending at a scale where
the direct minimum increment is strictly stronger. -/
theorem Checks.earlier {ys : List ℕ} (hc : Checks B x ys)
    (hi : 26≤ i) (hn : i+x<n) (hd : B∣i)
    (hu : a i+a x=a (i+x)) : Earlier n := by
  induction ys generalizing x with
  | nil =>
    rw [Checks] at hc
    by_contra he
    have hh := A211384Direct20.small_two he hc.1 hc.2.1 i hi hn (hc.2.2.trans hd)
    have := pos _ (show 0<x by omega)
    omega
  | cons y ys ih =>
    rw [Checks] at hc
    obtain ⟨hy,hy',hx,hd',hw,ht⟩ := hc
    rw [table_eq x (by omega) hx,table_eq y hy (by omega)] at hw
    exact ih ht (by omega) (narrow hu hy' (hd'.trans hd) hw)

/-- A divisibility test using only the small initial terms. -/
theorem index_table (hu : a i+a x=a (i+x)) (hd : B∣i)
    (h₀ : x<y) (hb : 0<B) (hb' : B≤2500000) (hy : y≤2500000)
    (hg : y≤x+Nat.gcd B y) (ha : table5 y∣table5 B) : y∣i := by
  rw [table_eq y (by omega) hy,table_eq B hb hb'] at ha
  exact force_index hu h₀ (ha.trans (term_dvd hd)) ((Nat.gcd_dvd_left B y).trans hd)
    (Nat.gcd_dvd_right B y) hg

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.Checks.earlier
#print axioms A211384Reflect19.Aligned.index_table
