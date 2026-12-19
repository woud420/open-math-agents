import A211384Track22OffsetLMersenneOrder

/-!
# Selecting a proper subproduct congruent to three modulo four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem mersenne_cancel (hp : IsPrime p) (hx : x%p≠0) (hh : x%p=x*y%p) :
    y%p=1 := by
  have hi := hp.large
  have hx' : ¬p∣x := fun hd => hx (Nat.mod_eq_zero_of_dvd hd)
  have hy : 0<y := by
    by_cases he : y=0
    · simp [he] at hh;omega
    omega
  have h₁ := Nat.dvd_sub_mod (n:=p) (x*y)
  have h₂ := Nat.dvd_sub_mod (n:=p) x
  rw [←hh] at h₁
  have h₃ : p∣x*(y-1) := by
    have he := Nat.mod_le x p
    rw [Nat.mul_sub_one,show x*y-x=x*y-x%p-(x-x%p) by omega]
    exact Nat.dvd_sub h₁ h₂
  obtain ⟨k,hk⟩ := (hp.coprime_of_not_dvd hx').dvd_of_dvd_mul_left h₃
  rw [show y=1+p*k by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem mersenne_split (hp : IsPrime p) (hl : p≤l.length) (hh : l.prod%p=1) :
    ∃ s u : List Nat, s ⊆ l ∧ u ⊆ l ∧ 0<s.length ∧ 0<u.length ∧
      s.length+u.length=l.length ∧ s.prod*u.prod=l.prod ∧ s.prod%p=1 ∧ u.prod%p=1 := by
  obtain ⟨i,j,hi,hj,he⟩ := mersenne_prefix hh hp.large
  let s := (l.take j).drop i
  let u := l.take i ++ l.drop j
  have h₀ : l.take i ++ s=l.take j := by
    unfold s
    have := List.take_append_drop i (l.take j)
    rwa [List.take_take,Nat.min_eq_left (by omega : i≤j)] at this
  have h₁ : s.prod*u.prod=l.prod := by
    unfold u
    rw [List.prod_append,←Nat.mul_assoc,Nat.mul_comm s.prod,←List.prod_append,
      h₀,←List.prod_append,List.take_append_drop]
  have h₂ : (l.take i).prod%p=(l.take i).prod*s.prod%p := by
    rw [←List.prod_append,h₀];exact he
  have h₃ : s.prod%p=1 := mersenne_cancel hp (mersenne_mod_split hh i) h₂
  have h₄ : u.prod%p=1 := by
    rw [←h₁,Nat.mul_mod,h₃,Nat.one_mul,Nat.mod_mod] at hh
    exact hh
  have h₅ : s.length=j-i := by unfold s;rw [List.length_drop,List.length_take];omega
  have h₆ : u.length=i+(l.length-j) := by
    unfold u;rw [List.length_append,List.length_take,List.length_drop];omega
  exact ⟨s,u,List.Subset.trans (List.drop_subset ..) (List.take_subset ..),
    List.append_subset.mpr ⟨List.take_subset ..,List.drop_subset ..⟩,by omega,
    by omega,by omega,h₁,h₃,h₄⟩

theorem mersenne_three_mod_four (he : (x*y)%4=3) : x%4=3 ∨ y%4=3 := by
  rw [Nat.mul_mod] at he
  have hx : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases hx with hx|hx|hx|hx <;> rw [hx] at he <;> omega

theorem mersenne_block (hp : IsPrime p) (hl : p≤l.length) (hh : l.prod%p=1)
    (ho : l.prod%4=3) :
    ∃ s : List Nat, s ⊆ l ∧ s.length<l.length ∧
      s.prod∣l.prod ∧ s.prod%p=1 ∧ s.prod%4=3 := by
  obtain ⟨s,u,hs,hu,hh',hi,hr,he,hp',hq⟩ := mersenne_split hp hl hh
  rw [←he] at ho
  rcases mersenne_three_mod_four ho with hm|hm
  · exact ⟨s,hs,by omega,⟨u.prod,he.symm⟩,hp',hm⟩
  exact ⟨u,hu,by omega,⟨s.prod,he.symm.trans (Nat.mul_comm ..)⟩,hq,hm⟩

end A211384Rounding
#print axioms A211384Rounding.mersenne_cancel
#print axioms A211384Rounding.mersenne_split
#print axioms A211384Rounding.mersenne_three_mod_four
#print axioms A211384Rounding.mersenne_block
