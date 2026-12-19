import A211384Track22EdgeWitness

/-!
# Three bounds suffice unless both sides use the first multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def threeCaps (p q z b n : Nat) :=
  2*a (p*z-1)*(2*a (q*z-1)) ≤ n*b ∧
  2*a (p*z-1)*K q z ≤ n ∧ K p z*(2*a (q*z-1)) ≤ n

theorem Crossing.of_three (h : Crossing p q z) (hc : threeCaps p q z b n)
    (hn : ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z))) :
    (test p q z).cap b n := by
  refine ⟨hc.1,hc.2.1,hc.2.2,?_⟩
  change K p z*K q z*a z≤n
  by_cases he : a (p*z)=modulus (p*z)
  · have hv := before_pitch h.hq h.hz (fun hv => hn ⟨he,hv⟩)
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : K q z*a z≤2*a (q*z-1))) hc.2.2
  have hu := before_pitch h.hp h.hz he
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : K p z*a z≤2*a (p*z-1))) hc.2.1

theorem Crossing.three_iff (h : Crossing p q z) (hb : 0<b)
    (hc : threeCaps p q z b n) (hl : T p q z*n < (test p q z).left) :
    (test p q z).fits b ↔ a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) :=
  ⟨fun hf => Classical.byContradiction fun hn =>
    h.cap_fail hb (h.of_three hc hn) hl hf, fun he => h.reset he.1 he.2 hb⟩

theorem Crossing.edge_three (h : Crossing p q z) (hb : 0<b)
    (hc : threeCaps p q z b (a (p*q*z-1)))
    (hn : ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z))) :
    ¬(edge p q z).fits b := by
  have ht : T p q z ≤ G p q z := Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  exact Test.cap_fail h.edge_valid hb (h.of_three hc hn)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h.gpos))

theorem Peak.edge_power (h : Peak p q (r^(k+2))) (hr : IsPrime r)
    (hc : threeCaps p q (r^(k+2)) (a (r^(k+2)-1)+2) (a (p*q*r^(k+2)-1))) :
    a (r^(k+2))=a (r^(k+2)-1)+1 := by
  have hz := Nat.pow_le_pow_left (show 2≤r from hr.large) (k+2)
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+2)
  have hh := h.crossing (by omega)
  exact (hh.edge_witness h.base (Nat.le_refl _) (Nat.one_dvd _) (by
    rw [show proposal a (r^(k+2)) 1 (r^(k+2))=a (r^(k+2)-1)+2 by unfold proposal next;omega]
    exact hh.edge_three (by omega) hc (h.exclude_power hr))).2.1

end A211384Rounding
#print axioms A211384Rounding.Crossing.of_three
#print axioms A211384Rounding.Crossing.three_iff
#print axioms A211384Rounding.Crossing.edge_three
#print axioms A211384Rounding.Peak.edge_power
