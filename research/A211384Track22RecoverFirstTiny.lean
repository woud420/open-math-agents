import A211384Track22RecoverFirstExtra

/-!
# Certifying the only initial equality for base two
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def tieTiny (x y : ℕ) : Bool :=
  let n := max 13 (x*y/2)
  decide (valuesAt x*valuesAt y < valuesAt n*valuesAt 2)

def checkTiny : Bool :=
  (List.range 4).all fun i => (List.range 12).all fun j => tieTiny (4+i) (6+j)

theorem tiny_ok : checkTiny = true := by decide +kernel

theorem FirstTie.after_two (h : FirstTie n z x y) : 2 < z := by
  have hz := h.base
  by_contra! he
  have hz' : z=2 := by omega
  subst z
  have hb := h.box
  have hx := h.left
  have hy := h.right
  have hv := h.late
  have ht := h.fit
  have hn : max 13 (x*y/2) ≤ n := by omega
  have hl : max 13 (x*y/2) ≤ 4096 := by
    have := Nat.mul_le_mul (show x ≤ 7 by omega) (show y ≤ 17 by omega)
    omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp tiny_ok (x-4)
    (List.mem_range.mpr (by omega))) (y-6) (List.mem_range.mpr (by omega))
  change tieTiny (4+(x-4)) (6+(y-6)) = true at hh
  rw [Nat.add_sub_of_le hx,Nat.add_sub_of_le hy] at hh
  have hs : valuesAt x*valuesAt y < valuesAt (max 13 (x*y/2))*valuesAt 2 :=
    of_decide_eq_true hh
  rw [table_sound x (by omega) (by omega),table_sound y (by omega) (by omega),
    table_sound _ (by omega) hl,table_sound 2 (by decide) (by decide)] at hs
  exact hs.not_ge ((Nat.mul_le_mul_right _ (term_mono hn)).trans h.contact)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tiny_ok
#print axioms A211384Rounding.LastFall.FirstTie.after_two
