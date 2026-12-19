import A211384Track22OffsetLMersenneFermat

/-!
# A common divisor of the Mersenne prime factors minus one and a prefix product lemma
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem mersenne_order (hr : IsPrime r) (hp : IsPrime p) (hd : p∣2^r-1) : r∣p-1 := by
  have hx := hp.large
  have hy := hr.large
  have h₀ := Nat.lt_two_pow_self (n:=r)
  have hh : 2^r%p=1 := by
    rw [show 2^r=2^r-1+1 by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
        Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hx]
  have ht := Nat.pow_dvd_pow 2 (by omega : 1≤r)
  rw [Nat.pow_one] at ht
  have ho : ¬2∣p := fun he => by have := Nat.dvd_trans he hd;omega
  have hg := mersenne_gcd hx hh (mersenne_fermat hp ho)
  apply Classical.byContradiction
  intro he
  rw [(hr.coprime_of_not_dvd he).gcd_eq_one,Nat.pow_one,
    Nat.mod_eq_of_lt (by omega : 2<p)] at hg
  contradiction

theorem mersenne_order_list (hr : IsPrime r) (hl : PrimesOver l t)
    (hd : l.prod∣2^r-1) : r∣l.prod-1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨hp,_⟩,hh⟩ := List.forall_mem_cons.mp hl
    rw [List.prod_cons] at hd ⊢
    have h₁ := mersenne_order hr hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
    have h₂ := ih hh (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
    have h₀ := Nat.lt_two_pow_self (n:=r)
    have hv := hr.large
    have ht := hp.large
    have hs := Nat.pos_of_dvd_of_pos (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
      (by omega : 0<2^r-1)
    have ha := Nat.dvd_add (Nat.dvd_mul_left_of_dvd h₂ p) h₁
    rw [Nat.mul_sub_one,show p*l.prod-p+(p-1)=p*l.prod-1 by
      have := Nat.le_mul_of_pos_right p hs;omega] at ha
    exact ha

theorem mersenne_mod_split (h : l.prod%p=1) :
    ∀ i, (l.take i).prod%p≠0 := by
  intro i he
  rw [←List.take_append_drop i l,List.prod_append,Nat.mul_mod,he,Nat.zero_mul,
      Nat.zero_mod] at h
  contradiction

theorem mersenne_prefix (h : l.prod%p=1) (hp : 1<p) :
    ∃ i j, i<j ∧ j<p ∧ (l.take i).prod%p=(l.take j).prod%p := by
  apply Classical.byContradiction
  intro he
  let s := (List.range p).map (fun i => (l.take i).prod%p)
  have hs : s.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hi hh
    exact he ⟨i,j,hi,List.mem_range.mp hj,hh⟩
  have ht : s ⊆ List.range' 1 (p-1) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have := mersenne_mod_split h i
    have := Nat.mod_lt (l.take i).prod (by omega : 0<p)
    exact List.mem_range'.mpr ⟨(l.take i).prod%p-1,by omega,by rw [Nat.one_mul];omega⟩
  have hh := hs.length_le_of_subset ht
  rw [List.length_range',show s.length=p by simp [s]] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.mersenne_order
#print axioms A211384Rounding.mersenne_order_list
#print axioms A211384Rounding.mersenne_mod_split
#print axioms A211384Rounding.mersenne_prefix
