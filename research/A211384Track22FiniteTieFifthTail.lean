import A211384Track22FiniteTieFifth

/-!
# Seven fifths tails after any odd cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat} {f : Nat → Nat}

theorem tie_fifth_tail (hf : ∀ r∈l, (f r)^5*r^7≤y) (ho : l.Pairwise (· < ·))
    (hl : ∀ r∈l, k+2≤r ∧ ¬2∣r) :
    (4*(l.map f).sum)^5*k^2≤5^5*y := by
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
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2 : k^2≤(r-2)^2)) (tie_fifth_combine hu ht)

theorem tie_fifth_front_term (hu : u^5*r^7≤y^5) (hw : 1000^5≤b^5*r^7) :
    1000*u≤b*y := by
  have ht := Nat.mul_le_mul_right (u^5) hw
  have hh : (1000*u)^5≤(b*y)^5 := by
    rw [Nat.mul_pow,Nat.mul_pow]
    exact Nat.le_trans ht (Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.mul_le_mul_left _ hu))
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left hg (by decide)))

theorem tie_fifth_tail_price (hu : (4*u)^5*r^2≤5^5*y^5) (hw : 1250^5≤b^5*r^2) :
    1000*u≤b*y := by
  have ht := Nat.mul_le_mul_right ((4*u)^5) hw
  have hh : (1000*u)^5≤(b*y)^5 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<5^5)
    exact Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.le_trans ht (Nat.le_trans
      (Nat.le_of_eq (by ring)) (Nat.le_trans (Nat.mul_le_mul_left (b^5) hu) (Nat.le_of_eq (by ring)))))
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left hg (by decide)))

end A211384Rounding
#print axioms A211384Rounding.tie_fifth_tail
#print axioms A211384Rounding.tie_fifth_front_term
#print axioms A211384Rounding.tie_fifth_tail_price
