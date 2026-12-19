import A211384Track22BendCost

/-!
# Two endpoint tests forcing the base step or any earlier proposed step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.split (h : Crossing p q z) (hb : 0<b) (hc : a z≤c)
    (hl : (test p q z).cost b<(test p q z).left*b)
    (hh : (test p q z).cost c<(test p q z).left*c) :
    a z<b := by
  exact Nat.lt_of_not_ge fun hv => (test p q z).blocked
    ((test p q z).cost_le hb hv hc hl hh) h.valid

def largest (z : Nat) := a (z-1)+modulus z

theorem Crossing.ends (h : Crossing p q z)
    (hi : 1<i) (hy : i≤z) (hd : d∣a i)
    (hl : (test p q z).cost (proposal a i d z)<(test p q z).left*proposal a i d z)
    (hh : (test p q z).cost (largest z)<(test p q z).left*largest z) :
    a i=a (i-1)+1 ∧ a z-(a i+(z-i))<d := by
  have := gap (by omega : i-1≤i)
  exact (proposal_excess (by omega) hd (gap hy)).mp
    (h.split proposal_pos (step_le h.hz) hl hh)

theorem Crossing.ends_base (h : Crossing p q z)
    (hl : (test p q z).cost (a (z-1)+2)<(test p q z).left*(a (z-1)+2))
    (hh : (test p q z).cost (largest z)<(test p q z).left*largest z) :
    a z=a (z-1)+1 := by
  have := h.split (by omega) (step_le h.hz) hl hh
  have hz := h.hz
  have := gap (by omega : z-1≤z)
  omega

theorem Crossing.ends_fail (h : Crossing p q z)
    (hl : (test p q z).cost (proposal a i d z)<(test p q z).left*proposal a i d z)
    (hh : (test p q z).cost (largest z)<(test p q z).left*largest z) :
    ¬(test p q z).fits (proposal a i d z) :=
  (test p q z).below (Nat.le_of_lt (h.split proposal_pos (step_le h.hz) hl hh)) hl

theorem Crossing.ends_one (h : Crossing p q z)
    (hl : (test p q z).cost (a (z-1)+2)<(test p q z).left*(a (z-1)+2))
    (hh : (test p q z).cost (largest z)<(test p q z).left*largest z) :
    ∀ d, 0<d → ¬(test p q z).fits (proposal a z d z) := by
  intro d hd
  have ht := h.ends_base hl hh
  have hh := Nat.mod_lt (a (z-1)+1) hd
  exact fun hf => (test p q z).below (by show a z≤a (z-1)+2;omega) hl
    (Test.down hf (by omega) (by unfold proposal next;omega))

end A211384Rounding
#print axioms A211384Rounding.Crossing.split
#print axioms A211384Rounding.Crossing.ends
#print axioms A211384Rounding.Crossing.ends_base
#print axioms A211384Rounding.Crossing.ends_fail
#print axioms A211384Rounding.Crossing.ends_one
