import A211384Track22FiniteTieCubeTail

/-!
# Bounding one distinguished cofactor at a time
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_list_split (l : List Nat) (f : Nat → Nat) (g : Nat → Bool) :
    (l.map f).sum=((l.filter g).map f).sum+((l.filter (fun x=>!(g x))).map f).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    cases hh : g r <;> simp [hh] <;> omega

theorem tie_list_unique (hf : 1000*f r≤b*y) (ho : l.Pairwise (· < ·))
    (hl : ∀ i∈l, i=r) :
    1000*(l.map f).sum≤b*y := by
  cases l with
  | nil => simp
  | cons i l =>
    obtain ⟨rfl,hl⟩ := List.forall_mem_cons.mp hl
    have he : l=[] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro j hj
      have := (List.pairwise_cons.mp ho).1 j hj
      have := hl j hj
      omega)
    simpa [he] using hf

theorem tie_list_pay (hf : ∀ r∈l, (f r)^3*r^4≤y^3) (ho : l.Pairwise (· < ·))
    (hw : 1000^3≤b^3*r^4) :
    1000*((l.filter (· == r)).map f).sum≤b*y := by
  by_cases hr : r∈l
  · apply tie_list_unique (tie_cube_front_term (hf _ hr) hw) (ho.filter _)
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  have hh : (l.filter (· == r))=[] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro i hi
    obtain ⟨hi,he⟩ := List.mem_filter.mp hi
    have : i=r := by simpa using he
    exact hr (this ▸ hi))
  simp [hh]

end A211384Rounding
#print axioms A211384Rounding.tie_list_split
#print axioms A211384Rounding.tie_list_unique
#print axioms A211384Rounding.tie_list_pay
