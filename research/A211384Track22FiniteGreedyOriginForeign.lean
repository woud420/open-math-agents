import A211384Track22FiniteGreedyOriginLedger

/-!
# Common factors from incomparable greedy indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginForeign (z j i : Nat) := 0< i ∧ i∣z ∧ ¬i∣j ∧ ¬j∣i

def OriginMinor (z j b : Nat) :=
  ∀ i,OriginForeign z j i → Nat.gcd (multiplier j) (multiplier i)∣b

theorem origin_value_mul (hx : 0<x) (hy : 0<y) (t : Nat) :
    (x*y).factorization t=x.factorization t+y.factorization t := by
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply]

theorem origin_value_lcm (hx : 0<x) (hy : 0<y) (t : Nat) :
    (Nat.lcm x y).factorization t=max (x.factorization t) (y.factorization t) := by
  rw [Nat.factorization_lcm hx.ne' hy.ne',Finsupp.sup_apply]

theorem origin_value_bound {l : Finset Nat} {f : Nat → Nat}
    (hh : ∀ i∈l,0<f i) (hd : ∀ i∈l,(f i).factorization t≤k) :
    (l.lcm f).factorization t≤k := by
  have pos (l : Finset Nat) (hh : ∀ i∈l,0<f i) : 0<l.lcm f := by
    apply Nat.pos_of_ne_zero
    exact fun h=>by obtain ⟨i,hi,he⟩ := Finset.lcm_eq_zero_iff.mp h; exact (hh i hi).ne' he
  induction l using Finset.induction_on with
  | empty => simp
  | @insert x l hx ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm _ _).factorization t≤k
    rw [origin_value_lcm (hh x (Finset.mem_insert_self ..)) (pos l
      (fun i hi=>hh i (Finset.mem_insert_of_mem hi)))]
    exact max_le (hd x (Finset.mem_insert_self ..)) (ih
      (fun i hi=>hh i (Finset.mem_insert_of_mem hi))
      (fun i hi=>hd i (Finset.mem_insert_of_mem hi)))

theorem origin_modulus_bound (hi : 0< i)
    (hd : ∀ u,0<u → u< i → u∣i → (a u).factorization t≤k) :
    (modulus i).factorization t≤k := by
  have hh : ∀ u∈i.properDivisors,0<a u :=
    fun _ hu=>positive ((corner_row_iff hi).mp hu).1
  have hv := Finset.prod_pos hh
  have he : 0< i.properDivisors.lcm a := Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd fun u hu=>Finset.dvd_prod_of_mem a hu) hv
  have hm : modulus i∣i.properDivisors.lcm a := (part_spec ..).mpr
    fun _ hu hl hd=>Finset.dvd_lcm ((corner_row_iff hi).mpr ⟨hu,hl,hd⟩)
  apply le_trans (joint_value_dvd (modulus_pos _) he hm t)
  apply origin_value_bound hh
  intro u hu
  obtain ⟨hp,hl,hd'⟩ := (corner_row_iff hi).mp hu
  exact hd u hp hl hd'

end A211384Rounding
#print axioms A211384Rounding.origin_modulus_bound
