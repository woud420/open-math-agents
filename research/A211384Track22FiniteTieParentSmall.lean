import A211384Track22FiniteTieParentCut

/-!
# The linear overhead after discarding small charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_parent_small (hx : 0<x) (w : Nat) :
    tieCostSum x ≤ tieParentSum x w+x*w^2 := by
  have hh : ∀ i, 0< i → tieBits i≤tieReduced w i+w^2 := by
    intro i hi
    rw [tieReduced]
    split
    · omega
    rename_i ht
    have hv := tie_mass_universal hi
    have hd := Nat.le_trans (Nat.pow_le_pow_left (Nat.lt_of_not_ge ht).le 3)
      (Nat.pow_le_pow_right (by omega : 0<w) (by decide : 3≤2*2))
    rw [Nat.pow_mul] at hd
    rw [Nat.zero_add]
    exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge (Nat.le_trans hv hd)
      (Nat.pow_lt_pow_left hg (by decide)))
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right (w^2)
    (tie_parent_card hx)) (tieParentSum x w))
  unfold tieCostSum tieParentSum
  have he : ∀ r∈tieCostList x, 0<x/r := fun _ hr=>(tie_parent_index hx hr).2.1
  generalize tieCostList x=l at *
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.forall_mem_cons.mp he
    have := ih hl
    have := hh _ hr
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem tie_parent_interval (hx : 2≤x) :
    ∃ d, 2≤d ∧ d≤x ∧ tieBits x≤2+tieCostSum d+(x.log2+1) := by
  obtain ⟨d,hd,ht,he⟩ := tie_mass_largest (by decide : 2≤2) hx
  refine ⟨d,hd,ht,?_⟩
  let u := 2+tieCostSum d
  have hm : a 2<2^u := Nat.lt_of_lt_of_le (by decide : a 2<2^2) (Nat.pow_le_pow_right
    (by decide) (Nat.le_add_right ..))
  have hv : modulus d≤2^u := Nat.le_trans (tie_parent_modulus (by omega))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have h₁ : a x<2^(u+(x.log2+1)) := by
    rw [Nat.pow_add,Nat.mul_comm]
    have h₂ := Nat.mul_le_mul_right (2^u) (Nat.lt_log2_self (n:=x))
    rw [Nat.succ_mul] at h₂
    have := Nat.mul_le_mul_left x hv
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.log2_self_le (positive (by omega : 0<x)).ne') h₁)

end A211384Rounding
#print axioms A211384Rounding.tie_parent_small
#print axioms A211384Rounding.tie_parent_interval
