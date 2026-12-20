import A211384Track22FiniteTieCube

/-!
# Upper bounds for one residue class of deep sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_cube_tail (hf : ∀ r∈l, (f r)^3*r^4≤y) (ho : l.Pairwise (· < ·))
    (hl : ∀ r∈l, k+6≤r ∧ r%6=k%6) :
    (2*(l.map f).sum)^3*k≤y := by
  induction l generalizing k with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hh,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hu,hf⟩ := List.forall_mem_cons.mp hf
    obtain ⟨hs,ho⟩ := List.pairwise_cons.mp ho
    have ht := ih hf ho (k:=r) (by
      intro i hi
      have := hl i hi
      have := hs i hi
      omega)
    rw [List.map_cons,List.sum_cons]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : k≤r-6)) (tie_cube_combine hu ht)

theorem tie_cube_front_term (hu : u^3*r^4≤y^3) (hw : 1000^3≤b^3*r^4) :
    1000*u≤b*y := by
  have ht := Nat.mul_le_mul_right (u^3) hw
  have hh : (1000*u)^3≤(b*y)^3 := by
    rw [Nat.mul_pow,Nat.mul_pow]
    exact Nat.le_trans ht (Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.mul_le_mul_left _ hu))
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left hg (by decide)))

theorem tie_cube_tail_price (hu : (2*u)^3*r≤y^3) (hw : 500^3≤b^3*r) :
    1000*u≤b*y := by
  have ht := Nat.mul_le_mul_right ((2*u)^3) hw
  have hh : (1000*u)^3≤(b*y)^3 := by
    rw [show (1000*u)^3=500^3*(2*u)^3 by ring,Nat.mul_pow b y]
    exact Nat.le_trans ht (Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.mul_le_mul_left _ hu))
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left hg (by decide)))

end A211384Rounding
#print axioms A211384Rounding.tie_cube_tail
#print axioms A211384Rounding.tie_cube_front_term
#print axioms A211384Rounding.tie_cube_tail_price
