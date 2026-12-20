import A211384Track22FiniteGreedyOriginBlocResult

/-!
# Accounting once for a small prime-power allowance across all deletion rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originScaled (p z B u : Nat) := residual (cofaceFree p z u) (B^(u.log2+1))
def originDamped (p z B i : Nat) := i.divisors.lcm (originScaled p z B)

theorem origin_scaled_pos {B : Nat} (hp : 0<p) (hi : 0< i) :
    0<originScaled p z B i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (coface_free_pos hp hi)

theorem origin_damped_dvd {B : Nat} (hp : 0<p) (hi : 0< i) :
    originDamped p z B i∣cofaceFree p z i := by
  apply Finset.lcm_dvd
  intro u hu
  have hd := (Nat.mem_divisors.mp hu).1
  exact Nat.dvd_trans (residual_dvd ..) (corner_restrict
    (positive (Nat.mul_pos hp (Nat.pos_of_dvd_of_pos hd hi))) (positive (Nat.mul_pos hp hi))
    (divides (Nat.mul_dvd_mul_left _ hd)) (Nat.dvd_refl _))

theorem origin_damped_pos {B : Nat} (hp : 0<p) (hi : 0< i) :
    0<originDamped p z B i :=
  Nat.pos_of_dvd_of_pos (origin_damped_dvd hp hi) (coface_free_pos hp hi)

theorem origin_damped_all {l : Finset Nat} (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) (B : Nat) :
    0<l.lcm (originDamped p z B) ∧
    faceOld p z l ∣ l.lcm (originDamped p z B)*B^(z.log2+1) := by
  constructor
  · exact Nat.pos_of_dvd_of_pos (Finset.lcm_mono_fun
      fun _ hi=>origin_damped_dvd hp ((prime_rows_iff hz).mp (hl hi)).1.1) (face_old_pos hp hz hl)
  apply Finset.lcm_dvd
  intro i hi
  have hv := ((prime_rows_iff hz).mp (hl hi)).1
  have hu : originScaled p z B i∣originDamped p z B i :=
    Finset.dvd_lcm (f:=originScaled p z B) (Nat.mem_divisors_self i hv.1.ne')
  apply Nat.dvd_trans ((residual_spec (coface_free_pos hp hv.1)).mp hu)
  exact Nat.mul_dvd_mul (Finset.dvd_lcm hi)
    (pow_dvd_pow _ (Nat.add_le_add_right (tie_log_drop hv.1 hv.2.1 hv.2.2).le _))

theorem Peak.origin_damped_bloc {B : Nat} (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hw : 0<w) (hb : 0<B)
    (hd : b^(primeRows z).card*z^k*B^(z.log2+1)≤w*slots p q z) :
    ∃ l⊆primeRows z,OriginLeast (originDamped p z B) (cofaceAsk q p z) (originWeight z b k) w l := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hh : CornerIndex z 1 := ⟨by decide,h.base,one_dvd _⟩
  obtain ⟨i,hi,_⟩ := prime_cut_above hh
  obtain ⟨h₁,h₂,h₃⟩ := h.step_resets (by omega) (by omega) hs hf
  have ht := Nat.mul_lt_mul_of_pos_left
    (coface_price h.pair.right.large h.pair.left.large hz').1 hw
  rw [slots_swap,←Nat.mul_assoc,face_old_exact h.pair.left h.base h₁ h₂,
    face_new_exact h.pair.left h.pair.right h.base h₁ h₂ h₃] at ht
  obtain ⟨hu,hv⟩ := origin_damped_all hp hz' (Finset.Subset.refl _) B
  have hx := Nat.le_of_dvd (Nat.mul_pos hu (Nat.pow_pos hb)) hv
  apply origin_bloc_min ⟨i,(prime_rows_iff hz').mpr hi⟩
  unfold OriginBloc
  apply Nat.lt_of_mul_lt_mul_right (a:=B^(z.log2+1))
  rw [Nat.mul_right_comm _ _ (B^(z.log2+1)),Nat.mul_assoc w]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _
    (le_trans (Nat.mul_le_mul_right _ (origin_all_weight hz' b k)) hd))
      (lt_of_lt_of_le ht (Nat.mul_le_mul_left _ hx))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_damped_bloc
