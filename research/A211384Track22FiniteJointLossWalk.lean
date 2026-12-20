import A211384Track22FiniteJointLossPowers

/-!
# Choose nested minimal divisors for every level of one prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointFirst (p z d t k i : Nat) :=
  CornerIndex z i ∧ t^k∣residual (a (p*i)) d ∧
    ∀ j, 0<j → j< i → j∣i → ¬t^k∣residual (a (p*j)) d

def JointWalk (p z d t n : Nat) (f : Nat → Nat) :=
  (∀ k, 0<k → k≤n → JointFirst p z d t k (f k)) ∧
    ∀ k l, 0<k → k≤l → l≤n → f k∣f l

theorem joint_walk_build (hi : CornerIndex z i) (hd : t^n∣residual (a (p*i)) d) :
    ∃ f, JointWalk p z d t n f ∧ ∀ k, 0<k → k≤n → f k∣i := by
  induction n generalizing i with
  | zero => exact ⟨fun _=>1,⟨fun _ hk hl=>by omega,fun _ _ _ _ _=>one_dvd _⟩,
      fun _ _ _=>one_dvd _⟩
  | succ n ih =>
    let P := fun j=>0<j ∧ j∣i ∧ t^(n+1)∣residual (a (p*j)) d
    obtain ⟨j,⟨hj,hji,h₁⟩,he⟩ := least_of_exists (P:=P)
      ⟨i,hi.1,Nat.dvd_refl _,hd⟩
    have hv : CornerIndex z j := ⟨hj,lt_of_le_of_lt (Nat.le_of_dvd hi.1 hji) hi.2.1,
      Nat.dvd_trans hji hi.2.2⟩
    obtain ⟨f,hf,hu⟩ := ih hv (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) h₁)
    let g := fun k=>if k≤n then f k else j
    refine ⟨g,⟨?_,?_⟩,?_⟩
    · intro k hk hl
      unfold g
      split
      · exact hf.1 k hk (by omega)
      rw [show k=n+1 by omega]
      exact ⟨hv,h₁,fun l hl ht hd hn=>he l ht ⟨hl,Nat.dvd_trans hd hji,hn⟩⟩
    · intro k l hk hl hn
      unfold g
      by_cases ha : l≤n
      · rw [if_pos (le_trans hl ha),if_pos ha]
        exact hf.2 k l hk hl ha
      rw [if_neg ha]
      split
      · exact hu _ hk (by omega)
      exact Nat.dvd_refl _
    intro k hk hl
    unfold g
    split
    · exact Nat.dvd_trans (hu _ hk (by omega)) hji
    exact hji

end A211384Rounding
#print axioms A211384Rounding.joint_walk_build
