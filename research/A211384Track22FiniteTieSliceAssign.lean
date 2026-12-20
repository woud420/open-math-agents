import A211384Track22FiniteTieSliceCrossUniform

/-!
# Assigning one independent multiplier to each necessary deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieAt (p x i : Nat) := residual (a (p*i)) (a x)

def TieAssign (p x b : Nat) (l : List Nat) :=
  ∀ i, 0< i → i<x → i∣x →
    tieAt p x i ∣ b^(i.log2+1)*tieJoin (tieAt p x) l

structure TieAssignment (p x b : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  ready : TieAssign p x b l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieAssign p x b m → l.length≤m.length

theorem tie_at_mono (hp : 0<p) (hi : 0< i) (hd : i∣d) :
    tieAt p x i∣tieAt p x d := by
  apply (residual_spec (positive (Nat.mul_pos hp hi))).mpr
  by_cases hd' : 0<d
  · exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hd)) ((residual_spec (positive (Nat.mul_pos hp hd'))).mp (Nat.dvd_refl _))
  have h₁ : a (p*d)=0 := by rw [show d=0 by omega,Nat.mul_zero];decide
  unfold tieAt residual
  rw [h₁,Nat.zero_div,Nat.zero_mul]
  exact Nat.dvd_zero _

theorem tie_assignment_exists (hp : IsPrime p) (hx : 0<x) (b : Nat) :
    ∃ l, TieAssignment p x b l := by
  have hp' := hp.large
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieAssign p x b l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ i, R i := by
    refine ⟨_,l,rfl,ho,fun _ hd=>(hl _).mp hd,?_⟩
    intro i hi he hd
    obtain ⟨r,d,hr,he,hd⟩ := prime_deletion he hd
    by_cases hv : r=p
    · subst r
      apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
      exact Nat.dvd_trans (divides (by rw [he];exact Nat.mul_dvd_mul_left _ hd))
        (Nat.dvd_mul_left ..)
    exact Nat.dvd_trans (tie_at_mono (by omega : 0<p) hi hd)
      (Nat.dvd_trans ((tie_join_dvd _).mp (Nat.dvd_refl _) d ((hl d).mpr
        ⟨r,hr,hv,he⟩)) (Nat.dvd_mul_left ..))
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

end A211384Rounding
#print axioms A211384Rounding.tie_at_mono
#print axioms A211384Rounding.tie_assignment_exists
