import A211384Track22OffsetLMersennePower

/-!
# Fermat's congruence for base two in Lean core
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem mersenne_mod_prod (l : List Nat) (p : Nat) :
    (l.map (fun x => 2*x%p)).prod%p=2^l.length*l.prod%p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,Nat.pow_succ',
      Nat.mod_mul_mod,Nat.mul_mod,ih,←Nat.mul_mod]
    congr 1
    ac_rfl

theorem mersenne_unique {l s : List Nat} (hl : l.Nodup) (hs : s.Nodup)
    (he : l.length=s.length) (hh : l ⊆ s) : l.Perm s := by
  apply (List.perm_ext_iff_of_nodup hl hs).mpr
  intro x
  refine ⟨fun hx => hh hx,?_⟩
  intro hx
  apply Classical.byContradiction
  intro hf
  have ha : (x::l).Nodup := List.nodup_cons.mpr ⟨hf,hl⟩
  have hd := ha.length_le_of_subset (show x::l ⊆ s from by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact hx
    exact hh h)
  rw [List.length_cons] at hd
  omega

theorem mersenne_residues (hp : 1<p) (ho : ¬2∣p) :
    ((List.range' 1 (p-1)).map (fun x => 2*x%p)).Perm (List.range' 1 (p-1)) := by
  let l := List.range' 1 (p-1)
  have hh (x) (hx : x∈l) : 1≤x ∧ x<p ∧
      (2*x%p=2*x ∨ 2*x%p+p=2*x) := by
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
    rw [Nat.one_mul] at he
    refine ⟨by omega,by omega,?_⟩
    by_cases hs : 2*x<p
    · exact .inl (Nat.mod_eq_of_lt hs)
    exact .inr (by rw [Nat.mod_eq_sub_mod (by omega : 2*x≥p),Nat.mod_eq_of_lt (by omega)];omega)
  refine mersenne_unique ?_ (List.nodup_range') (by rw [List.length_map]) ?_
  · apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range' 1).imp_of_mem
    intro i j hi hj hij
    have := hh i hi
    have := hh j hj
    change 2*i%p≠2*j%p
    omega
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have := hh x hx
  have := Nat.mod_lt (2*x) (by omega : 0<p)
  exact List.mem_range'.mpr ⟨2*x%p-1,by omega,by rw [Nat.one_mul];omega⟩

theorem mersenne_nonzero (hp : IsPrime p) (hl : ∀ x∈l, 1≤x ∧ x<p) :
    ¬p∣l.prod := by
  induction l with
  | nil => intro hh;have := Nat.le_of_dvd (by decide : 0<1) hh;have := hp.large;omega
  | cons x l ih =>
    obtain ⟨⟨hx,hh⟩,ht⟩ := List.forall_mem_cons.mp hl
    intro hd
    rw [List.prod_cons] at hd
    exact ih ht ((hp.coprime_of_not_dvd (fun h =>
      Nat.not_le_of_lt hh (Nat.le_of_dvd hx h))).dvd_of_dvd_mul_left hd)

theorem mersenne_fermat (hp : IsPrime p) (ho : ¬2∣p) : 2^(p-1)%p=1 := by
  let l := List.range' 1 (p-1)
  have hh := list_perm_product (mersenne_residues hp.large ho)
  have ha := mersenne_mod_prod l p
  change (l.map (fun x => 2*x%p)).prod=l.prod at hh
  rw [hh,show l.length=p-1 by rw [List.length_range']] at ha
  have hi : ¬p∣l.prod := by
    apply mersenne_nonzero hp
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
    rw [Nat.one_mul] at he
    omega
  have hm := Nat.dvd_sub_mod (n:=p) (2^(p-1)*l.prod)
  have ht := Nat.dvd_sub_mod (n:=p) l.prod
  rw [←ha] at hm
  have hx := Nat.dvd_sub hm ht
  have hy := Nat.mod_le l.prod p
  have hu : p∣l.prod*(2^(p-1)-1) := by
    rw [Nat.mul_sub_one,Nat.mul_comm]
    exact (by rw [show 2^(p-1)*l.prod-l.prod=
      2^(p-1)*l.prod-l.prod%p-(l.prod-l.prod%p) by omega];exact hx)
  obtain ⟨k,hk⟩ := (hp.coprime_of_not_dvd hi).dvd_of_dvd_mul_left hu
  have he := Nat.lt_two_pow_self (n:=p-1)
  rw [show 2^(p-1)=1+p*k by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.large]

end A211384Rounding
#print axioms A211384Rounding.mersenne_mod_prod
#print axioms A211384Rounding.mersenne_unique
#print axioms A211384Rounding.mersenne_residues
#print axioms A211384Rounding.mersenne_nonzero
#print axioms A211384Rounding.mersenne_fermat
