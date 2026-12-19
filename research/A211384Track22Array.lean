import A211384Track22Window

/-!
# Greedy recurrence from the original A211384 array definition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}

/- The next two definitions are copied from OMAStatements.S_oeis_a211384.
The statement's conjecture is not imported. -/
def terms : Nat → Array Nat
  | 0 => #[0, 1, 3]
  | steps + 1 =>
    let prev := terms steps
    let n := steps + 3
    let multiple := (List.range n).foldl (fun acc d =>
      if 0 < d ∧ n % d = 0 then Nat.lcm acc (prev[d]?.getD 1) else acc) 1
    let last := prev[n - 1]?.getD 0
    prev.push ((last / multiple + 1) * multiple)

def a (n : Nat) : Nat :=
  (terms (n - 2))[n]?.getD 0

def part (n k : Nat) :=
  (List.range k).foldl (fun acc d =>
    if 0 < d ∧ n % d = 0 then Nat.lcm acc (a d) else acc) 1

def modulus (n : Nat) := part n n

theorem part_step (n k : Nat) :
    part n (k+1) = if 0 < k ∧ n % k = 0 then Nat.lcm (part n k) (a k)
                  else part n k := by
  unfold part
  rw [List.range_succ, List.foldl_append]
  rfl

theorem part_spec (n k t : Nat) :
    part n k ∣ t ↔ ∀ d, 0 < d → d < k → d ∣ n → a d ∣ t := by
  induction k with
  | zero =>
    constructor
    · intro _ d _ hd;omega
    exact fun _ => Nat.one_dvd _
  | succ k ih =>
    rw [part_step]
    by_cases h : 0<k ∧ n%k=0
    · rw [if_pos h]
      constructor
      · intro he d hp hd hf
        by_cases hh : d = k
        · subst d
          exact Nat.dvd_trans (Nat.dvd_lcm_right ..) he
        exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left ..) he) d hp (by omega) hf
      intro he
      exact Nat.lcm_dvd (ih.mpr fun d hp hd => he d hp (by omega))
        (he k h.1 (by omega) (Nat.dvd_of_mod_eq_zero h.2))
    rw [if_neg h,ih]
    constructor
    · intro he d hp hd hf
      have hn : d ≠ k := by
        intro hdk
        subst d
        exact h ⟨hp,Nat.mod_eq_zero_of_dvd hf⟩
      exact he d hp (by omega) hf
    exact fun he d hp hd => he d hp (by omega)

theorem size (s : Nat) : (terms s).size=s+3 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [terms,Array.size_push,ih]

theorem entry (s : Nat) (hi : i<s+3) : (terms s)[i]? = some (a i) := by
  induction s with
  | zero =>
    have hh : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hh with rfl|rfl|rfl <;> rfl
  | succ s ih =>
    by_cases he : i=s+3
    · subst i
      rw [a,show s+3-2=s+1 by omega]
      have ht : s+3<(terms (s+1)).size := by rw [size];omega
      rw [getElem?_pos (terms (s+1)) (s+3) ht]
      rfl
    have hh : i<(terms s).size := by rw [size];omega
    rw [terms,Array.getElem?_push_lt hh,←getElem?_pos (terms s) i hh]
    exact ih (by omega)

theorem recurrence {n : Nat} (hn : 3≤n) :
    a n=(a (n-1)/modulus n+1)*modulus n := by
  obtain ⟨s,he⟩ : ∃ s, n=s+3 := ⟨n-3,by omega⟩
  subst n
  let F := fun acc d => if 0<d ∧ (s+3)%d=0 then
    Nat.lcm acc ((terms s)[d]?.getD 1) else acc
  have hh (k : Nat) (hl : k≤s+3) :
      (List.range k).foldl F 1=part (s+3) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,ih (by omega),part_step]
      simp only [List.foldl_cons,List.foldl_nil,F,entry s (by omega : k<s+3),
        Option.getD_some]
  have hm := hh (s+3) (Nat.le_refl _)
  have hl := entry s (by omega : s+3-1<s+3)
  have hw := entry (s+1) (by omega : s+3<s+1+3)
  have ht {α : Type} (xs : Array α) (x : α) (n : Nat) (hn : n=xs.size) :
      (xs.push x)[n]?=some x := by rw [hn,Array.getElem?_push_size]
  rw [terms,ht _ _ _ (size s).symm,hl,Option.getD_some] at hw
  unfold F at hm
  rw [hm] at hw
  exact (Option.some.inj hw).symm

end A211384Rounding
#print axioms A211384Rounding.part_spec
#print axioms A211384Rounding.entry
#print axioms A211384Rounding.recurrence
