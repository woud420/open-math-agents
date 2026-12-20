import A211384Track22FiniteGreedyOriginShield

/-!
# Tracing a private prime to an earlier pair inside the supplying divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginInside (p q i u v : Nat) := u∣i ∧ (p=q → v∣i)

theorem origin_inside_depth (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hc : ∀ u v, CornerIndex z u → CornerIndex z v → OriginInside p q i u v →
      originJoint p q z d u v∣b)
    (hx : CornerIndex z x) (hy : CornerIndex z y) (he : OriginInside p q i x y)
    (ht : x+y≤n) :
    cornerRaw p q z x y∣b^(x.log2+y.log2+1)*d := by
  induction n generalizing x y with
  | zero => have := hx.1;omega
  | succ n ih =>
    have hl : cornerBefore p q z x y∣b^(x.log2+y.log2)*d := by
      apply (corner_before_spec hz).mpr
      intro u v hv
      have hg := hv.depth hx hy
      have h₁ := hv.2.2.2.2
      have h₂ : OriginInside p q i u v :=
        ⟨Nat.dvd_trans hv.2.2.1 he.1,fun hh=>Nat.dvd_trans hv.2.2.2.1 (he.2 hh)⟩
      exact Nat.dvd_trans (ih hv.1 hv.2.1 h₂ (by omega)) (Nat.mul_dvd_mul_right
        (Nat.pow_dvd_pow _ hg) _)
    have hp' := Nat.zero_lt_of_lt hp.large
    have hq' := Nat.zero_lt_of_lt hq.large
    have hr := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hx hy)
      (requirement_pos hp' hq' hz)
    have hh := hc _ _ hx hy he
    unfold originJoint at hh
    rw [corner_identity hp hq hz hx hy] at hr hh ⊢
    rw [Nat.pow_succ']
    exact corner_strip_discount (Nat.pos_of_mul_pos_right hr) (Nat.pos_of_mul_pos_left hr) hl hh

theorem origin_inside_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (q*z)=modulus (q*z)) (hi : CornerIndex z i)
    (hc : ∀ u v, CornerIndex z u → CornerIndex z v → OriginInside p q i u v →
      originJoint p q z d u v∣b) :
    originFoot p q z i∣b^(2*z.log2-1)*d := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hh (j : Nat) (hj : CornerIndex z j) (he : p=q → j∣i) :
      cornerRaw p q z i j∣b^(2*z.log2-1)*d := by
    have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
    have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
    exact Nat.dvd_trans (origin_inside_depth hp hq hz hc hi hj ⟨Nat.dvd_refl _,he⟩ (Nat.le_refl _))
      (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (by omega)) _)
  unfold originFoot
  split
  · exact hh i hi (fun _=>Nat.dvd_refl _)
  rename_i hn
  apply (residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp' hi.1))
    (positive (Nat.mul_pos hq' hz)))).mpr
  rw [ha,Nat.mul_comm (a (p*i)),Nat.mul_comm p q]
  exact corner_step_left hq hp.large hz hz (Nat.dvd_refl _) hi.1 hi.2.2 fun j hj hl hd=>
    ((corner_raw_spec hp' hq' hi ⟨hj,hl,hd⟩).mp
      (hh j ⟨hj,hl,hd⟩ (fun hh=>False.elim (hn hh)))).swap

end A211384Rounding
#print axioms A211384Rounding.origin_inside_depth
#print axioms A211384Rounding.origin_inside_cap
