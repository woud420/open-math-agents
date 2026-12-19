import A211384Track22LevelMod

/-!
# Separating a single exceptional deletion in the modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def corePart (r z k : Nat) :=
  (List.range k).foldl (fun l i => if 0<i ∧ i∣z ∧ r∣i then Nat.lcm l (a i) else l) 1

def CoreMod (r z : Nat) := corePart r z z

theorem core_spec (r z k t : Nat) :
    corePart r z k ∣ t ↔ ∀ i, 0<i → i<k → i∣z → r∣i → a i∣t := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi hl;omega
    exact fun _ => Nat.one_dvd _
  | succ k ih =>
    rw [show corePart r z (k+1)=(if 0<k ∧ k∣z ∧ r∣k then
      Nat.lcm (corePart r z k) (a k) else corePart r z k) by
        simp only [corePart,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]]
    constructor
    · intro h i hi hl hd hr
      by_cases he : i=k
      · subst i
        rw [if_pos ⟨hi,hd,hr⟩] at h
        exact Nat.dvd_trans (Nat.dvd_lcm_right ..) h
      apply (ih.mp _) i hi (by omega) hd hr
      split at h
      · exact Nat.dvd_trans (Nat.dvd_lcm_left ..) h
      exact h
    intro h
    have hh := ih.mpr (fun i hi hl hd hr=>h i hi (by omega) hd hr)
    split
    · rename_i he
      exact Nat.lcm_dvd hh (h _ he.1 (by omega) he.2.1 he.2.2)
    exact hh

theorem coreMod_spec (r z t : Nat) :
    CoreMod r z ∣ t ↔ ∀ i, 0<i → i<z → i∣z → r∣i → a i∣t :=
  core_spec r z z t

theorem core_dvd (r z : Nat) : CoreMod r z ∣ modulus z :=
  (coreMod_spec ..).mpr fun i hi hl hd _ =>
    (part_spec z z (part z z)).mp (Nat.dvd_refl _) i hi hl hd

theorem core_lcm (hr : IsPrime r) (hx : 0<x) :
    modulus (r*x) = Nat.lcm (CoreMod r (r*x)) (a x) := by
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (core_dvd ..) (in_modulus hr.large hx))
  apply (part_spec _ _ _).mpr
  intro i hi hl hd
  by_cases hh : r∣i
  · exact Nat.dvd_trans ((coreMod_spec ..).mp (Nat.dvd_refl _) i hi hl hd hh)
      (Nat.dvd_lcm_left ..)
  have hv := (hr.coprime_of_not_dvd hh).symm.dvd_of_dvd_mul_left hd
  exact Nat.dvd_trans (divides hv) (Nat.dvd_lcm_right ..)

end A211384Rounding
#print axioms A211384Rounding.core_spec
#print axioms A211384Rounding.coreMod_spec
#print axioms A211384Rounding.core_dvd
#print axioms A211384Rounding.core_lcm
