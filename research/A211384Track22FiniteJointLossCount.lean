import A211384Track22FiniteJointLossReserve

/-!
# A growing supply of distinct prime bases unless one of the powers is very large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_power_count {l : Finset Nat}
    (h : Prior n) (hz : 1<z) (hn : z≤n) (hh : 72≤jointBits z)
    (hw : a (z-1)<(∏ t∈l,jointQuart d t)^768)
    (hm : ∀ t∈l,jointQuart d t≤z^m) :
    jointLog z<540672*m*jointBits z*l.card := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  obtain ⟨hx,_,hv,_⟩ := joint_bits_lower hz (by omega)
  have he : (∏ t∈l,jointQuart d t)≤(z^m)^l.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' hm
  have hx' := le_trans he (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (le_trans hv (Nat.pow_le_pow_right (by decide)
      (by omega : jointLog z+1≤2*jointLog z))) m) l.card)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=768 := ⟨_,rfl⟩
  rw [←ha₀] at hw
  have ht := lt_of_le_of_lt ho (Nat.pow_lt_pow_left
    (lt_of_lt_of_le hw (Nat.pow_le_pow_left hx' _)) (by omega))
  rw [←Nat.pow_mul 2 (2*jointLog z),←Nat.pow_mul 2 _ l.card,
    ←Nat.pow_mul 2 _ a₀,←Nat.pow_mul] at ht
  have hc := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ht
  rw [Nat.pow_two,show 2*jointLog z*m*l.card*a₀*(352*jointBits z)=
    540672*m*jointBits z*l.card*jointLog z by rw [ha₀];ring] at hc
  exact Nat.lt_of_mul_lt_mul_right hc

theorem joint_power_count {l : Finset Nat} (h : Peak p q z)
    (hh : 72≤jointBits z) (m : Nat)
    (hw : a (z-1)<(∏ t∈l,jointQuart d t)^768) :
    jointLog z<540672*m*jointBits z*l.card ∨ ∃ t∈l,z^m<jointQuart d t := by
  apply or_iff_not_imp_right.mpr
  intro he
  push Not at he
  exact h.before.joint_power_count h.base (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
    hh hw he

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_power_count
#print axioms A211384Rounding.joint_power_count
