import A211384Track22FiniteOrbitLayerValue

/-!
# A chain of new occurrences of one prime with disjoint valuation ranges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitLayerRun (q d t b : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | j+1, x => ∃ u, 0<u ∧ u∣x ∧ t∣originPiece q d u ∧ t∣multiplier (q*u) ∧
      d.factorization t+j*b < (a (q*u)).factorization t ∧
      (a (q*u)).factorization t ≤ d.factorization t+(j+1)*b ∧
      orbitLayerRun q d t b j u

theorem orbit_layer_run (hq : IsPrime q) (hx : 0<x) (hd : a x∣d)
    (hh : 0<d) (ht : IsPrime t) (hb : 0<b)
    (hm : ∀ i, 0< i → i∣x → originPiece q d i∣b)
    (he : d.factorization t + k*b.factorization t < (a (q*x)).factorization t) :
    orbitLayerRun q d t (b.factorization t) (k+1) x := by
  induction k generalizing x with
  | _ =>
    obtain ⟨u,hu,hv,hl,_hmod,hg,_hprev⟩ := orbit_layer_value hq hx hd hh ht
      (Nat.le_add_right _ _) he
    have hf := joint_value_dvd (origin_piece_pos (Nat.zero_lt_of_lt hq.large) hu d)
      hb (hm u hu hv) t
    have hi : t∣originPiece q d u := by
      by_contra! hi
      rw [Nat.factorization_eq_zero_of_not_dvd hi] at hg
      omega
    rw [orbitLayerRun]
    refine ⟨u,hu,hv,hi,Nat.dvd_trans hi (Nat.gcd_dvd_right ..),hl,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    first
    | exact True.intro
    | rename_i k ih
      apply ih hu (Nat.dvd_trans (divides hv) hd) (fun i hi hi' => hm i hi (Nat.dvd_trans hi' hv))
      rw [Nat.succ_mul] at hl
      omega

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_run
