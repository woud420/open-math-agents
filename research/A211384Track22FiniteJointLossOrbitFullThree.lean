import A211384Track22FiniteJointLossOrbitComplete
import A211384Track22FiniteSpanRise

/-!
# The seven halves bound when the least prime is three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_three (h : Prior n) (hn : 3*x≤n)
    (hx : 10000≤x) (ho : ¬2∣3*x) (hm : a (3*x)=modulus (3*x))
    (ha : a (2*(3*x))=modulus (2*(3*x))) (hc : (3*x).primeFactors.card=7) :
    (8*a (2*(3*x)))^2≤a (3*x-1)^7 := by
  have h₀ : 3∈(3*x).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_mul_right ..,by omega⟩
  let e := (3*x).primeFactors.erase 3
  have hh : e.card=6 := by
    unfold e
    rw [Finset.card_erase_of_mem h₀,hc]
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0<e.card)
  let v := e.max' ⟨w,hw⟩
  have hv : v∈e := Finset.max'_mem _ _
  have hc' : (e.erase v).card=5 := by rw [Finset.card_erase_of_mem hv,hh]
  let f := (e.erase v).orderEmbOfFin hc'
  have hf (i : Fin 5) : JointTern x (f i) := joint_tern_any ho
    (Finset.mem_erase.mp ((e.erase v).orderEmbOfFin_mem hc' i)).2
  have h₁ := h.joint_tern_all hn (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) hx
  have h₂ (i : Fin 5) : f i<v := by
    have hi := Finset.mem_erase.mp ((e.erase v).orderEmbOfFin_mem hc' i)
    exact lt_of_le_of_ne (Finset.le_max' _ _ hi.2) hi.1
  have hr := joint_tern_any ho hv
  have h₃ : 19≤v := by
    have hv' := hr.range
    have := h₂ 4
    have ha := (hf 0).range
    have hb := (hf 1).range
    have hd := (hf 2).range
    have he := (hf 3).range
    have hi := (hf 4).range
    have hj := f.strictMono (by decide : (0:Fin 5)<1)
    have hk := f.strictMono (by decide : (1:Fin 5)<2)
    have hl := f.strictMono (by decide : (2:Fin 5)<3)
    have hm := f.strictMono (by decide : (3:Fin 5)<4)
    omega
  have h₄ := Nat.mul_le_mul_right (jointTern x v) h₃
  rw [hr.eq] at h₄
  have := hr.pos
  have h₅ := h.span_rise_repeat hr.pos (by decide : 0<1) (m:=2) (by omega)
  rw [Nat.one_mul] at h₅
  have h₆ : jointTernQ x v^2≤a (3*x-1) := le_trans
    (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt hr.pos)))
    (le_trans h₅ (term_mono (by omega)))
  have hy := joint_tern_cover (by omega) ho hm ha
  have he : Finset.univ.image f=e.erase v := Finset.image_orderEmbOfFin_univ _ hc'
  have ht : ∏ i∈e,jointTernQ x i=jointTernQ x v*jointTernCost x (f 0) (f 1) (f 2) (f 3) (f 4) := by
    rw [←Finset.mul_prod_erase e _ hv,←he,Finset.prod_image f.injective.injOn,
      Fin.prod_univ_five,jointTernCost]
  rw [ht] at hy
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hy) 2)
  have h₇ := Nat.mul_le_mul h₆ (Nat.pow_le_pow_left (Nat.mul_le_mul h₁
    (term_mono (by omega : 2*x≤3*x-1))) 2)
  exact le_trans (le_of_eq (by ring)) (le_trans h₇ (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_three
