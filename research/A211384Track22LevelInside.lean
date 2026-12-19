import A211384Track22LevelComposite
import A211384Track22StepStrict

/-!
# Composite proper divisors giving an entire family of smaller quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def LowDivisor (p q z b : Nat) :=
  ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧ ¬IsPrime x ∧
    Q p x≤Q p (q*x) ∧ Q p (q*x)<Q p z ∧ ¬residual (Q p z) (Q p (q*x))∣b ∧
    ∀ d, 1<d → d∣x → Q p d≤Q p (q*d) ∧ Q p (q*d)≤Q p (q*x)

theorem Peak.row_inside (h : Peak p q z) (hz : 24≤z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (hb : 0<b) (hr : ¬RowRoom p q z b)
    (hw : 0<w) (hs : (test p q z).oneSided w) (hf : (test p q z).fits w) :
    LowDivisor p q z b := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have he := (h.step_resets hz hw hs hf).2.2
  obtain ⟨r,x,ht,hi,hx,hu,hv,hl,hm⟩ := h.row_escape hc ho hb hr he
  subst z
  refine ⟨r,x,ht,hi,rfl,hu,fun hy=>h.step_loss (by omega) ht hy hw hs hf,hv,hl,hm,?_⟩
  intro d hd hd'
  obtain ⟨k,hk⟩ := hd'
  rw [Nat.mul_comm] at hk
  have hk' := Nat.pos_of_mul_pos_right (by omega : 0<k*d)
  have ho' : p≠2 ∨ ¬2∣k := ho.imp_right fun hh hh'=> hh
    (Nat.dvd_trans hh' (by rw [hk];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)))
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index ht.large (by omega : 0<x))
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hy := Nat.le_mul_of_pos_left d hk'
  refine ⟨h.before p q d h.pair hd (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hn),?_⟩
  rw [hk,Nat.mul_left_comm q k]
  exact h.before.scale h.pair.left (by have := lt_index hq (by omega : 0<d);omega)
    hk' ho' (by rw [Nat.mul_left_comm k q,←hk,←Nat.mul_assoc];exact hn)

end A211384Rounding
#print axioms A211384Rounding.Peak.row_inside
