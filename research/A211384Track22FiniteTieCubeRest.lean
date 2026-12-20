import A211384Track22FiniteTieCubeList

/-!
# The odd cofactor tail after thirteen with multiples of three removed
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_cube_rest (hf : ∀ r∈l, (f r)^3*r^4≤y^3) (ho : l.Pairwise (· < ·))
    (hl : ∀ r∈l, 13<r ∧ ¬2∣r ∧ ¬3∣r) :
    1000*(l.map f).sum≤438*y := by
  let g := fun r : Nat=>r%6==5
  have h₁ := tie_cube_tail (k:=11) (l:=l.filter g) (f:=f)
    (fun r hr=>hf r (List.mem_filter.mp hr).1) (ho.filter _) (by
      intro r hr
      obtain ⟨hr,he⟩ := List.mem_filter.mp hr
      have := hl r hr
      have : r%6=5 := by simpa [g] using he
      omega)
  have h₂ := tie_cube_tail (k:=13) (l:=l.filter (fun r=>!(g r))) (f:=f)
    (fun r hr=>hf r (List.mem_filter.mp hr).1) (ho.filter _) (by
      intro r hr
      obtain ⟨hr,he⟩ := List.mem_filter.mp hr
      have := hl r hr
      have : r%6≠5 := by simpa [g] using he
      have : r%6=1 := by
        have := Nat.mod_lt r (by decide : 0<6)
        interval_cases h : r%6 <;> omega
      omega)
  have h₃ := tie_cube_tail_price (b:=225) h₁ (by decide)
  have h₄ := tie_cube_tail_price (b:=213) h₂ (by decide)
  rw [tie_list_split l f g]
  omega

theorem tie_list_take (hf : ∀ r∈l, (f r)^3*r^4≤y^3) (ho : l.Pairwise (· < ·))
    (hw : 1000^3≤b^3*r^4)
    (ht : ∀ l' : List Nat, (∀ v∈l', v∈l ∧ v≠r) → l'.Pairwise (· < ·) →
      1000*(l'.map f).sum≤c*y) :
    1000*(l.map f).sum≤(b+c)*y := by
  rw [tie_list_split l f (· == r),Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (tie_list_pay hf ho hw)
    (ht _ (fun v hv=>by simpa using hv) (ho.filter _))

end A211384Rounding
#print axioms A211384Rounding.tie_cube_rest
#print axioms A211384Rounding.tie_list_take
