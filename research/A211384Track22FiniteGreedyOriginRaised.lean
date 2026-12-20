import A211384Track22FiniteGreedyOriginDampedResult

/-!
# Prime deletions omitting the first direction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_caps_forget (hp : 0<p) (hz : 0<z) :
    faceOld p z (primeRows z) = faceOld p z (originCaps p z) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    by_cases he : p∣z/i
    · have hu := ((prime_rows_iff hz).mp hi).1
      apply (residual_spec (positive (Nat.mul_pos hp hu.1))).mpr
      exact Nat.dvd_mul_left_of_dvd (divides (Nat.dvd_trans (Nat.mul_dvd_mul_right he _)
        (dvd_of_eq hu.complement.2.2))) _
    exact Finset.dvd_lcm (f:=cofaceFree p z) (Finset.mem_filter.mpr ⟨hi,he⟩)
  exact Finset.lcm_dvd fun _ hi=>Finset.dvd_lcm (Finset.mem_filter.mp hi).1

def originRaised (p q i : Nat) := Q p (q*i)

theorem origin_raised_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hv : ∀ i∈originCaps p z,G p (z/i) (q*i)∣c) :
    (originCaps p z).lcm (originRaised p q) ∣ faceNext p q z (primeRows z)*c := by
  apply Finset.lcm_dvd
  intro i hi
  have hu := ((origin_caps_iff hz).mp hi).1.1
  have hd := Nat.mul_dvd_mul (Finset.dvd_lcm (f:=cofaceAsk q p z) (Finset.mem_filter.mp hi).1)
    (hv i hi)
  apply Nat.dvd_trans _ hd
  rw [←hu.complement.2.2,coface_ask_eq hq hp (Nat.zero_lt_of_lt hu.complement.1) hu.1,
    Nat.mul_div_cancel _ hu.1,G,residual_mul]
  exact Nat.dvd_refl _

theorem origin_raised_pos {l : Finset Nat} (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) : 0<l.lcm (originRaised p q) := by
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  exact fun _ hi=>(q_pos hp (Nat.mul_pos hq ((prime_rows_iff hz).mp (hl hi)).1.1)).ne'

theorem Peak.origin_raised_all (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hc : 0<c) (hw : 0<w)
    (hv : ∀ i∈originCaps p z,G p (z/i) (q*i)∣c)
    (hd : d^(originCaps p z).card*z^k*b^(z.log2+1)*c≤w*slots p q z) :
    OriginBloc (originDamped p z b) (originRaised p q) (originWeight z d k) w (originCaps p z) := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hh : originCaps p z⊆primeRows z := Finset.filter_subset ..
  have ht := Nat.mul_lt_mul_of_pos_left
    (coface_price h.pair.right.large h.pair.left.large hz').1 hw
  obtain ⟨h₁,h₂,h₃⟩ := h.step_resets (by omega) (by omega) hs hf
  rw [slots_swap,←Nat.mul_assoc,face_old_exact h.pair.left h.base h₁ h₂,
    face_new_exact h.pair.left h.pair.right h.base h₁ h₂ h₃,origin_caps_forget hp hz'] at ht
  obtain ⟨hu,hx⟩ := origin_damped_all hp hz' hh b
  have hy := Nat.le_of_dvd (Nat.mul_pos hu (Nat.pow_pos hb)) hx
  have hg := Nat.le_of_dvd (Nat.mul_pos (face_new_pos h.pair.left.large hq hz'
    (Finset.Subset.refl _)) hc) (origin_raised_dvd hp hq hz' hv)
  have ha : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(originCaps p z).card*z^k := by
    unfold originWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact Nat.mul_le_mul_left _ (origin_cap_weight hz' p k (Finset.Subset.refl _))
  unfold OriginBloc
  apply Nat.lt_of_mul_lt_mul_right (a:=b^(z.log2+1))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hg))
  have h₄ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) (lt_of_lt_of_le ht
    (Nat.mul_le_mul_left _ hy))
  convert h₄ using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raised_all
