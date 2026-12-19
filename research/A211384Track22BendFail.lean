import A211384Track22BendShare

/-!
# A shared interior threshold forcing failure of the original rounding test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.shared (h : Crossing p q z)
    (hp : a (p*z)≠modulus (p*z)) (hq : a (q*z)≠modulus (q*z))
    (hs : share p q z (a (z-1)+2)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧
    a z=a (z-1)+1 := by
  have hl := h.share_low (by omega) hs
  refine ⟨?_,h.single_base hp hq hl⟩
  intro d hd hf
  have hm := Nat.mod_lt (a (z-1)+1) hd
  exact h.single (by omega) hp hq hl (Test.down hf (by omega) (by unfold proposal next;omega))

theorem Crossing.shared_upper (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) (hh : share p q z (largest z)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧
    a z=a (z-1)+1 := by
  have hl := h.share_low (by omega) hs
  have ht := h.share_low (by unfold largest;omega) hh
  exact ⟨h.ends_one hl ht,h.ends_base hl ht⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.shared
#print axioms A211384Rounding.Crossing.shared_upper
