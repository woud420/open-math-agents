import A211384Aligned24Filter

/-!
# A residue sieve combining three earlier divisors of one index
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

private def below (d D : ℕ) : Prop := 0<d ∧ d≤2500000 ∧ d∣D
private instance (d D : ℕ) : Decidable (below d D) := by unfold below;infer_instance

private theorem divide {d : ℕ} (h : below d B) (hd : B∣i) : table5 d∣a i := by
  rw [table_eq d h.1 h.2.1]
  exact term_dvd (h.2.2.trans hd)

def Residue (D x y s t z : ℕ) : Prop :=
  0<x ∧ x<y ∧ y≤2500000 ∧ below s D ∧ below t D ∧ below z D ∧
    table5 x<Nat.gcd (Nat.lcm (Nat.lcm (table5 s) (table5 t)) (table5 z)) (table5 y)

instance residue_decidable (D x y s t z : ℕ) : Decidable (Residue D x y s t z) := by
  unfold Residue
  infer_instance

theorem Residue.sound (h : Residue B x y s t z) (hd : B∣i) (hu : a i+a x=a (i+x)) :
    i%y+x<y := by
  obtain ⟨hx₀,hx,hy,hs,ht,hz,ha⟩ := h
  have h₀ := Nat.lcm_dvd (Nat.lcm_dvd (divide hs hd) (divide ht hd)) (divide hz hd)
  rw [table_eq x hx₀ (by omega),table_eq y (by omega) hy] at ha
  exact short_residue hu hx (ha.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right _ (pos y (by omega)))
    (Nat.gcd_dvd_gcd_of_dvd_left _ h₀)))

theorem no_small_residue (h : Aligned n p q l V) (hr : r.Prime) (hs : r≤2000) (hl : ¬r∣l+1) :
    ¬r∣(l+1)*(p-1)+(l+1) := by
  have hp := h.limits.1
  rw [←Nat.mul_succ,show (p-1).succ=p by omega]
  intro hh
  rcases hr.dvd_mul.mp hh with hd|hd
  · exact hl hd
  exact ((Nat.dvd_prime h.left).mp hd).elim hr.ne_one (by omega)

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.Residue.sound
#print axioms A211384Reflect19.Aligned.no_small_residue
