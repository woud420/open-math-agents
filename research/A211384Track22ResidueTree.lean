import A211384Track22SmallProduct

/-!
# A certificate for short products in the units modulo fifteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

def safe15 (p : Nat) (k : Nat) (l : List Nat) : Bool :=
  match k,l with
  | 0,_ | _,[] => p%15 != 1
  | k+1,q::s => safe15 (p*q) k s && safe15 p (k+1) s

theorem safe15_valid (h : ∀ s : List Nat, s.Sublist l → s.length≤k → (p*s.prod)%15≠1) :
    safe15 p k l = true := by
  induction l generalizing p k with
  | nil => cases k <;> simpa [safe15] using h [] (List.nil_sublist _) (by simp)
  | cons q l ih =>
    cases k with
    | zero => simpa [safe15] using h [] (List.nil_sublist _) (by simp)
    | succ k =>
      rw [safe15,Bool.and_eq_true]
      constructor
      · apply ih
        intro s hs hl
        rw [Nat.mul_assoc,←List.prod_cons]
        exact h _ (hs.cons_cons _) (by rw [List.length_cons];omega)
      · exact ih (fun s hs => h s (hs.cons _))

def residueTree (testEnd : List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0,_,l => testEnd l
  | k+1,u,l => units15.all fun p =>
      (decide (u<p) || !(safe15 p 3 l)) || residueTree testEnd k p (p::l)

theorem residueTree_valid {testEnd : List Nat → Bool}
    (h : residueTree testEnd k u l=true) (hl : s.length=k) (hs : s ⊆ units15)
    (hp : s.Pairwise (· ≤ ·)) (hu : ∀ p∈s, p≤u) (hc : clear15 (s++l)) :
    testEnd (s++l)=true := by
  induction k generalizing s l u with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hl,List.nil_append]
    exact h
  | succ k ih =>
    rcases List.eq_nil_or_concat s with rfl|⟨r,p,hr⟩
    · simp at hl
    rw [List.concat_eq_append] at hr
    subst s
    obtain ⟨hh,_,ht⟩ := List.pairwise_append.mp hp
    rw [List.append_assoc,List.singleton_append] at hc ⊢
    have he : safe15 p 3 l=true := by
      apply safe15_valid
      intro s hs hl
      rw [←List.prod_cons]
      exact hc _ ((hs.cons_cons p).trans (List.sublist_append_right _ _)) (by simp)
        (by rw [List.length_cons];omega)
    have hj := hu p (by simp)
    have hv := List.all_eq_true.mp (show units15.all _=true from by rw [residueTree] at h;exact h)
      p (hs (by simp))
    simp only [he,Nat.not_lt_of_le hj,decide_false,Bool.not_true,Bool.or_self,
      Bool.false_or] at hv
    exact ih hv (by simpa using hl) (fun _ ha => hs (List.mem_append_left _ ha)) hh
      (fun _ ha => ht _ ha p (by simp)) hc


def maximal15 (l : List Nat) : Bool :=
  l ∈ [[2,2,2,7,11], [2,2,2,13,14], [2,7,7,7,11], [2,13,13,13,14],
       [7,7,7,8,14], [7,8,8,8,14], [8,8,8,11,13], [8,11,13,13,13]]

set_option maxHeartbeats 2000000 in
theorem six_impossible : residueTree (fun _ => false) 6 14 []=true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem five_types : residueTree maximal15 5 14 []=true := by decide +kernel

end A211384Rounding
#print axioms A211384Rounding.safe15_valid
#print axioms A211384Rounding.residueTree_valid
#print axioms A211384Rounding.six_impossible
#print axioms A211384Rounding.five_types
