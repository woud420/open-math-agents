import A211384Track22FiniteTieFifthTail

/-!
# The entire odd cofactor series contracts at seven fifths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_fifth_pay (hf : ∀ r∈l, (f r)^5*r^7≤y^5) (ho : l.Pairwise (· < ·))
    (hw : 1000^5≤b^5*r^7) :
    1000*((l.filter (· == r)).map f).sum≤b*y := by
  by_cases hr : r∈l
  · apply tie_list_unique (tie_fifth_front_term (hf _ hr) hw) (ho.filter _)
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  have hh : (l.filter (· == r))=[] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro i hi
    obtain ⟨hi,he⟩ := List.mem_filter.mp hi
    have : i=r := by simpa using he
    exact hr (this ▸ hi))
  simp [hh]


theorem tie_fifth_take (hf : ∀ r∈l, (f r)^5*r^7≤y^5) (ho : l.Pairwise (· < ·))
    (hw : 1000^5≤b^5*r^7)
    (ht : ∀ l' : List Nat, (∀ v∈l', v∈l ∧ v≠r) → l'.Pairwise (· < ·) →
      1000*(l'.map f).sum≤c*y) :
    1000*(l.map f).sum≤(b+c)*y := by
  rw [tie_list_split l f (· == r),Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (tie_fifth_pay hf ho hw)
    (ht _ (fun v hv=>by simpa using hv) (ho.filter _))

theorem tie_fifth_odd (hf : ∀ r∈l, (f r)^5*r^7≤y^5) (ho : l.Pairwise (· < ·))
    (hl : ∀ r∈l, 3≤r ∧ ¬2∣r) :
    1000*(l.map f).sum≤954*y := by
  apply tie_fifth_take (b:=215) (c:=739) (r:=3) hf ho (by decide)
  intro l₁ hl₁ h₁
  have hf₁ := fun r hr=>hf r (hl₁ r hr).1
  apply tie_fifth_take (b:=106) (c:=633) (r:=5) hf₁ h₁ (by decide)
  intro l₂ hl₂ h₂
  have hf₂ := fun r hr=>hf₁ r (hl₂ r hr).1
  apply tie_fifth_take (b:=66) (c:=567) (r:=7) hf₂ h₂ (by decide)
  intro l₃ hl₃ h₃
  have hf₃ := fun r hr=>hf₂ r (hl₃ r hr).1
  apply tie_fifth_take (b:=47) (c:=520) (r:=9) hf₃ h₃ (by decide)
  intro l₄ hl₄ h₄
  apply tie_fifth_tail_price (r:=9) _ (by decide)
  refine tie_fifth_tail (fun r hr=>hf₃ r (hl₄ r hr).1) h₄ ?_
  intro r hr
  obtain ⟨hr,hv₄⟩ := hl₄ r hr
  obtain ⟨hr,hv₃⟩ := hl₃ r hr
  obtain ⟨hr,hv₂⟩ := hl₂ r hr
  obtain ⟨hr,hv₁⟩ := hl₁ r hr
  obtain ⟨he,hh⟩ := hl r hr
  exact ⟨by omega,hh⟩

end A211384Rounding
#print axioms A211384Rounding.tie_fifth_pay
#print axioms A211384Rounding.tie_fifth_take
#print axioms A211384Rounding.tie_fifth_odd
