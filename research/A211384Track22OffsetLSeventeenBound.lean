import A211384Track22OffsetLSeventeenPack
import A211384Track22MixedNarrow

/-!
# Bounding the third prime and the largest prime at bounded multiplicity
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.off_seventeen_bound (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 17 q r s x → r<w := by
  obtain ⟨u,hu⟩ := hg.mixed_narrow seventeenPrime (by decide) b
  obtain ⟨v,hv⟩ := hg.off_seventeen_gaps b
  obtain ⟨j,hj⟩ := hg.triples.high (b^15)
  refine ⟨u+17*(v+1000*(j+10000)),?_⟩
  intro n q r s x f
  apply Nat.lt_of_not_ge
  intro hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu _ _ _ _ _ f (by omega)
  obtain ⟨h₅,h₆⟩ := hv n q r s f.before f.hq f.hr f.hs (by omega) (by omega)
    (by omega) (by omega) (by omega) f.grid
  obtain ⟨i,hi⟩ := high_exists (by omega : 1<j+2)
  have hq : 1000*(j+10000)≤q := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<17)
    exact Nat.le_trans (Nat.mul_le_mul_left 17 (Nat.le_add_left ..))
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans hw (by omega)))
  clear hw
  have hx := f.hx
  have h₇ := Nat.le_mul_of_pos_right r hx
  have h₈ := Nat.le_mul_of_pos_right s hx
  have h₉ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<r)
  have h₀ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  have ha := Nat.mul_le_mul_left q (Nat.mul_le_mul_right x (Nat.le_of_lt h₆))
  rw [Nat.mul_assoc,Nat.mul_left_comm q 6] at ha
  have hb := Nat.mul_le_mul_right (s*x) (show 6*q+1≤r from h₅)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hb
  have hc := Nat.mul_le_mul_right (s*x) (show 2*r+1≤17*q from h₃)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at hc
  have hd := Nat.mul_le_mul_right (r*(s*x)) (by omega : 6000≤q)
  have he := hi.bound
  exact Nat.not_le_of_lt (hj _ _ (by omega) hi)
    (f.before.off_seventeen_cost (by omega) hi.large ha (by omega : 6*(q*(s*x))+100≤r*(s*x))
      (by omega) (by omega) hd (by have := f.below;omega) f.first f.mid f.last f.pmid
      f.plast f.top f.endpoint f.price)

theorem AboveTwo.off_seventeen_scaled (hg : AboveTwo) (b l : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 17 q r s x → x≤l → s<w := by
  obtain ⟨u,hu⟩ := hg.off_seventeen_bound b
  obtain ⟨w,hw⟩ := hg.mixed_largest seventeenPrime (by decide) b (u*l)
  exact ⟨w,fun n q r s x f hl => hw _ _ _ _ _ f
    (Nat.mul_le_mul (Nat.le_of_lt (hu n q r s x f)) hl)⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.off_seventeen_bound
#print axioms A211384Rounding.AboveTwo.off_seventeen_scaled
