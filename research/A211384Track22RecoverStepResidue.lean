import A211384Track22RecoverStepFit

/-!
# A short interval in each complete reduced residue progression
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

/-- The shift puts the desired residue 9 at the origin. -/
def stepHit (k l J p : ℕ) : Prop := J*((k*p+3*l)%(12*l)) < 12*l

instance (k l J p : ℕ) : Decidable (stepHit k l J p) :=
  inferInstanceAs (Decidable (J*((k*p+3*l)%(12*l)) < 12*l))

theorem step_residue {J : ℕ} (hj : 12 ≤ J) (hl : 0 < l)
    (hk : J*l + 12*l ≤ J*k) (hh : stepHit k l J p) :
    (k*p/l)%12=9 ∧ k*(p-1) ≤ l*(k*p/l-1) ∧ l*(k*p/l) ≤ k*p := by
  let s := (k*p+3*l)%(12*l)
  have hs : J*s < 12*l := hh
  have hu := (Nat.mul_le_mul_right s hj).trans_lt hs
  have hv : s+l ≤ k := by
    have he := Nat.add_lt_add_right hs (J*l)
    rw [←Nat.mul_add] at he
    exact (Nat.lt_of_mul_lt_mul_left (he.trans_le (by omega : 12*l + J*l ≤ J*k))).le
  have ht : s<l := by omega
  have he := Nat.div_add_mod (k*p+3*l) (12*l)
  let r := (k*p+3*l)/(12*l)
  have hx : 12*l*r+s=k*p+3*l := he
  have hr : r ≠ 0 := by
    intro he
    rw [he,Nat.mul_zero] at hx
    omega
  obtain ⟨u,he'⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [he',Nat.mul_succ] at hx
  have hy : k*p/l=12*u+9 := ((Nat.div_mod_unique hl).mpr
    (show s+l*(12*u+9)=k*p ∧ s<l from ⟨by linarith,ht⟩)).1
  rw [hy,Nat.mul_sub,Nat.mul_one,show 12*u+9-1=12*u+8 by omega]
  refine ⟨by omega,?_,?_⟩
  · apply Nat.sub_le_iff_le_add.mpr
    linarith
  linarith

theorem step_perm {A B : ℕ} (hd : 0 < d) (hc : d.Coprime B) (f : ℕ → ℕ) :
    ∑ i ∈ range d, f ((A+B*i)%d) = ∑ j ∈ range d, f j := by
  let g := fun i => (A+B*i)%d
  have hi : Set.InjOn g ↑(range d) := by
    intro i hi j hj he
    have hh : A+B*i ≡ A+B*j [MOD d] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl A) hh)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have he : (range d).image g = range d := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hd)
    exact (card_image_of_injOn hi).ge
  exact (sum_image (f:=f) (g:=g) hi).symm.trans (by rw [he])

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_residue
#print axioms A211384Rounding.LastFall.step_perm
