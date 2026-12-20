import A211384Track22FiniteJointLossSlopePair

/-!
# Every surviving prime power fits an earlier diagonal loss or an adjusted pair of complete block deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointShelf (p q z : Nat) := Nat.lcm (riseZ p q z)
  (jointPushLcm p z*jointPushLcm q z*jointInside p q z)

def jointShelfAll (p q z : Nat) :=
  jointOutside p z*jointOutside q z*jointShelf p q z

theorem joint_shelf_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<jointShelf p q z :=
  Nat.lcm_pos (rise_z_pos hp hz) (Nat.mul_pos
    (Nat.mul_pos (joint_push_lcm_pos hp) (joint_push_lcm_pos hq)) (joint_inside_pos hp hq hz))

theorem joint_shelf_all_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<jointShelfAll p q z :=
  Nat.mul_pos (Nat.mul_pos (joint_outside_pos hp) (joint_outside_pos hq))
    (joint_shelf_pos hp hq hz)

theorem joint_shelf_pay (hp : 1<p) (hq : 1<q) (he : p≠q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hu : r≠s) (hv : r≠p) (hw : s≠q) :
    jointPushLcm p z*jointPushLcm q z*jointBlockCell p q z r s∣jointShelfAll p q z := by
  apply Nat.dvd_trans (Nat.mul_dvd_mul_left _ (joint_inside_charge hp hq he hr hs hu hv hw))
  rw [Nat.mul_left_comm]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)

theorem Peak.joint_shelf_prime (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht₀ : t∈(requirement p q z).primeFactors) :
    t^((requirement p q z).factorization t)∣jointShelfAll p q z := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  have h₀ : riseZ p q z∣jointShelfAll p q z :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_lcm_left ..) _
  have hc : ¬IsPrime z := by
    intro ha
    obtain ⟨r,hr,hd,hn⟩ := h.joint_mixed hz hs hf z
    exact hn ((ha.factors _ hd).resolve_left (by have := hr.large;omega))
  obtain ⟨ht,hd,ht'⟩ := Nat.mem_primeFactors.mp ht₀
  have h₁ := ht.factorization_pos_of_dvd ht' hd
  by_cases he : p=q
  · subst q
    have h₂ := (h.step_resets (by omega) (by omega) hs hf).2.1
    have h₃ := (rise_square_cover hp h.base hc h₂).2
    rw [Nat.one_mul] at h₃
    exact Nat.dvd_trans ((ht.pow_dvd_iff_le_factorization ht').mpr (le_refl _))
      (Nat.dvd_trans h₃ h₀)
  let n := (requirement p q z).factorization t
  obtain ⟨f,g,ha⟩ := h.joint_grid_walk hz hs hf (prime_iff.mpr ht) h₁
  have hi := ha.2.2.2.1.1 n h₁ (le_refl _)
  have hj := ha.2.2.2.2.1 n h₁ (le_refl _)
  obtain ⟨r,hr⟩ := joint_complement_exists hi.1
  obtain ⟨s,hs⟩ := joint_complement_exists hj.1
  obtain ⟨hr',hrd,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs',hsd,_⟩ := Nat.mem_primeFactors.mp hs
  have hr₀ := Nat.mem_primeFactors.mpr ⟨hr',Nat.dvd_trans hrd hi.1.complement.2.1,hz'.ne'⟩
  have hs₀ := Nat.mem_primeFactors.mpr ⟨hs',Nat.dvd_trans hsd hj.1.complement.2.1,hz'.ne'⟩
  obtain ⟨h₂,_,_,h₃,h₄⟩ := ha.cell hp hq (Nat.le_refl n) (Nat.le_refl n) (by omega)
  by_cases hh : r=s
  · subst s
    rw [show n+n-n=n by omega] at h₂
    exact Nat.dvd_trans h₂ (Nat.dvd_trans (joint_common_delete hp' hq' hi.1 hj.1 hr₀ hrd hsd) h₀)
  refine Nat.dvd_trans (joint_push_pair hp' hq' (prime_iff.mpr ht) hi.1 hj.1 hr₀ hs₀ hrd hsd
    (hi.sat hp hq ha.1 ha.2.1 h₁).le (hj.sat hq hp ha.1 (by unfold n;rw [need_symm p q]) h₁).le)
    (joint_shelf_pay hp.large hq.large he hr₀ hs₀ hh ?_ ?_)
  · exact fun h=>h₃ (h ▸ hrd)
  exact fun h=>h₄ (h ▸ hsd)

end A211384Rounding
#print axioms A211384Rounding.joint_shelf_pos
#print axioms A211384Rounding.joint_shelf_all_pos
#print axioms A211384Rounding.joint_shelf_pay
#print axioms A211384Rounding.Peak.joint_shelf_prime
