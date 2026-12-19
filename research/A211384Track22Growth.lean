import A211384Track22Array

/-!
# Growth and divisibility of the actual sequence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


theorem modulus_of_pos {n : Nat} (hp : ∀ d, 0<d → d<n → 0<a d) :
    0<modulus n := by
  have h (k : Nat) (hl : k≤n) : 0<part n k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih =>
      rw [part_step]
      split
      · rename_i hh
        exact Nat.lcm_pos (ih (by omega)) (hp k hh.1 (by omega))
      exact ih (by omega)
  exact h n (Nat.le_refl _)

theorem greedy_above (hp : 0<k) : x<(x/k+1)*k :=
  (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)

theorem positive {n : Nat} (hn : 0<n) : 0<a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hh : 3≤n
    · have hp := modulus_of_pos (n:=n) fun d hd hl => ih d hl hd
      rw [recurrence hh]
      exact Nat.mul_pos (Nat.succ_pos _) hp
    have : n=1 ∨ n=2 := by omega
    rcases this with rfl|rfl <;> decide

theorem modulus_pos (n : Nat) : 0<modulus n :=
  modulus_of_pos fun _ hd _ => positive hd

theorem increases (i : Nat) : a i<a (i+1) := by
  by_cases hh : 3≤i+1
  · rw [recurrence hh,Nat.add_sub_cancel]
    exact greedy_above (modulus_pos _)
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl <;> decide

theorem gap (h : i≤j) : a i+(j-i)≤a j := by
  induction j with
  | zero => have : i=0 := by omega
            subst i
            exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · subst i
      rw [Nat.sub_self,Nat.add_zero]
      exact Nat.le_refl _
    have hh := ih (by omega)
    have := increases j
    omega

theorem above (h : 1<i) : i<a i := by
  have hh := gap (by omega : 2≤i)
  have : a 2=3 := by decide
  omega

theorem modulus_dvd (h : 3≤i) : modulus i ∣ a i := by
  rw [recurrence h]
  exact Nat.dvd_mul_left ..

theorem divides (h : i ∣ j) : a i ∣ a j := by
  by_cases hj : j=0
  · subst j
    rw [show a 0=0 by decide]
    exact Nat.dvd_zero _
  by_cases he : i=j
  · subst i
    exact Nat.dvd_refl _
  have hh := Nat.le_of_dvd (by omega : 0<j) h
  have hi := Nat.pos_of_dvd_of_pos h (by omega)
  by_cases hl : 3≤j
  · have hx := (part_spec j j (part j j)).mp (Nat.dvd_refl _)
    exact Nat.dvd_trans (hx i hi (by omega) h) (modulus_dvd hl)
  have : i=1 := by omega
  rw [this,show a 1=1 by decide]
  exact Nat.one_dvd _

theorem growth : Growth a := ⟨gap,above,divides⟩

theorem at_unit (hi : 1<i) (hm : 1<m) (hu : a i=a (i-1)+1) :
    (m+1)*a i≤a (m*i) := growth.unit_scale hi hm hu

end A211384Rounding
#print axioms A211384Rounding.positive
#print axioms A211384Rounding.increases
#print axioms A211384Rounding.gap
#print axioms A211384Rounding.divides
#print axioms A211384Rounding.growth
#print axioms A211384Rounding.at_unit
