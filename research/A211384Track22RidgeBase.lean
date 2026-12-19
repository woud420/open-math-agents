import A211384Track22RidgeStep

/-!
# Failure at every proposed bound unless both sides reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Test.divided_lt {r : Test} (hd : r.divided b c) (hb : 0<b)
    (hf : r.fits b) (hr : r.fits r.value) : c<r.value := by
  have hs := Test.divided_start hd hb (Nat.le_refl _) hf
  have hl : b<r.value := by
    apply Nat.lt_of_not_ge
    intro hh
    have he := Nat.le_antisymm (hs hh) hd.1
    exact r.below (Nat.le_trans hh hd.1) hd.2.2 (by rwa [he])
  have ht := Test.divided_start hd hb (Nat.le_of_lt hl)
  have hh := ht hr (Nat.le_refl _)
  exact Nat.lt_of_le_of_ne hh fun he => r.blocked (he ▸ hd.2.2) hr

theorem Test.divided_value {r : Test} (hd : r.divided b c) (hg : r.guard c)
    (hb : 0<b) (hf : r.fits b) (hr : r.fits r.value) :
    c<r.value ∧ r.xp<r.kp*r.value ∧ r.xq<r.kq*r.value := by
  have h := Test.divided_lt hd hb hf hr
  exact ⟨h,Test.divided_both hd hg hb (Nat.le_trans hd.1 (Nat.le_of_lt h)) hr
    (Nat.le_refl _)⟩

def dividedCheck (p q z b c : Nat) :=
  (test p q z).divided b c ∧ (test p q z).guard c

theorem Crossing.divided_reset (h : Crossing p q z) (hb : 0<b)
    (hd : dividedCheck p q z b c) (hf : (test p q z).fits b) :
    c<a z ∧ a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) := by
  obtain ⟨hc,hp,hq⟩ := Test.divided_value hd.1 hd.2 hb hf h.valid
  have aux {r} (hr : 1<r) (hl : a (r*z-1)<K r z*a z) :
      a (r*z)=modulus (r*z) :=
    Classical.byContradiction fun hn=>Nat.not_le_of_lt hl (before_pitch hr h.hz hn)
  exact ⟨hc,aux h.hp hp,aux h.hq hq⟩

theorem Crossing.divided_iff (h : Crossing p q z) (hb : 0<b)
    (hd : dividedCheck p q z b c) :
    (test p q z).fits b ↔ a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) :=
  ⟨fun hf=>(h.divided_reset hb hd hf).2,fun he=>h.reset he.1 he.2 hb⟩

theorem Crossing.divided_base (h : Crossing p q z)
    (hd : dividedCheck p q z (a (z-1)+2) c)
    (hn : ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z))) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hz := h.hz
  have hf := fun ht => hn ((h.divided_iff (by omega) hd).mp ht)
  refine ⟨?_,(h.witness (by omega : 1<z) (Nat.le_refl _) (Nat.one_dvd _) ?_).2.1⟩
  · intro d hh he
    have := Nat.mod_lt (a (z-1)+1) hh
    exact hf (Test.down he (by omega) (by unfold proposal next;omega))
  rwa [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]

end A211384Rounding
#print axioms A211384Rounding.Test.divided_lt
#print axioms A211384Rounding.Test.divided_value
#print axioms A211384Rounding.Crossing.divided_iff
#print axioms A211384Rounding.Crossing.divided_base
