import A211384Track22FiniteJointLossMildDuoStrict

/-!
# Eliminating the last pair of large deletions below nine times the original index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_duo_pick (hc : (jointMarginSet d).card=2) :
    ∃ p r,p<r ∧ jointMarginSet d={p,r} := by
  obtain ⟨p,r,hp,he⟩ := Finset.card_eq_two.mp hc
  rcases lt_or_gt_of_ne hp with hh|hh
  · exact ⟨p,r,hh,he⟩
  exact ⟨r,p,hh,by rw [he,Finset.pair_comm]⟩

set_option maxHeartbeats 500000 in
theorem Peak.joint_duo_exclude (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (hq' : q≤43) (he : a (q*(z/5))≤1458*a (6*x)) (ht : 6*x<q*(z/5))
    (hl : 5*((q*(z/5))/5)<6*x) (hu : q*(z/5)≤6*x+3) (ha : a (6*x)=modulus (6*x))
    (hc' : (jointMarginSet (6*x)).card=2) : False := by
  obtain ⟨p,r,hpr,hset⟩ := joint_duo_pick hc'
  have hsup := h.joint_fold_support hz hs hf hh ho hc h₅
  obtain ⟨b,hb,hb'⟩ := joint_sign_small hsup ht hu hl
  rw [hset] at hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb
  have hr' : 37≤r := by clear * - hb hb' hpr;omega
  have hp : p∈jointMarginSet (6*x) := by rw [hset];simp
  have hr : r∈jointMarginSet (6*x) := by rw [hset];simp
  obtain ⟨hp',hp₁,hp₂⟩ := joint_margin_mem hp
  have hp₀ := joint_margin_gap hsup rfl hl ht hu hp' hp₂ hp₁
  have hx : 0<x := by clear * - hl;omega
  obtain ⟨hi,hi',hi₀⟩ := joint_duo_point hp hx ht hq' hp₀
  obtain ⟨hj,hj',_⟩ := joint_duo_point hr hx ht hq' (by omega)
  have hm : (∏ b∈jointMarginSet (6*x),Q 2 (3*x/b))=Q 2 (3*x/p)*Q 2 (3*x/r) := by
    rw [hset,Finset.prod_insert (by simp [hpr.ne]),Finset.prod_singleton]
  have hk := h.joint_duo_high hz hs hf hh hd ho hc h₅ hq hq' he ht hu ha
  rw [hm] at hk
  have h₄ := h.before.joint_duo_limit (Nat.le_mul_of_pos_left _ (by omega)) ht hq'
    hx hi' hj' hpr hk
  have h₅' := joint_duo_close hx hi' hj' hi₀ hk
  have hv := Nat.mul_le_mul_right (z/5) hq'
  have hv' := Nat.mul_le_mul_right (z/5) hq
  rw [Nat.mul_comm p] at hi'
  rw [Nat.mul_comm r] at hj'
  have h₆ := joint_duo_range hp' (joint_margin_mem hr).1 hp₀ hpr hr' h₄ h₅'
    (i:=3*x/p) (j:=3*x/r) (x:=z/5)
    (by rw [Nat.mul_assoc,hi'];clear * - hv' hu;omega)
    (by rw [Nat.mul_assoc,hi'];clear * - hv ht;omega)
    (by rw [Nat.mul_assoc,hj'];clear * - hv' hu;omega)
    (by rw [Nat.mul_assoc,hj'];clear * - hv ht;omega)
  exact h.joint_duo_strict hz hs hf hh hd ho hc h₅ hq hq' he ht hu ha h₆ hi hj hm

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_duo_exclude
