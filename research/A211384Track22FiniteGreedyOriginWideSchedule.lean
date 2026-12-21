import A211384Track22FiniteGreedyOriginWideBound

/-!
# Accommodating many doubling steps and an arbitrary covering family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_schedule (hi : 0< i) (hu : 0<u) (ho : ¬2∣u) (j : Nat) :
    ∃ k,0<k ∧ ¬2∣k ∧ 2^j*((u+1)*i)≤k+i ∧ k+1≤2^j*((u+1)*i) := by
  have h₀ := Nat.one_le_pow j 2 (by decide)
  have h₁ : 2^j*((u+1)*i)≥2 := by
    exact le_trans (le_trans (by omega : 2≤u+1) (Nat.le_mul_of_pos_right _ hi))
      (Nat.le_mul_of_pos_left _ h₀)
  have he : 2∣2^j*((u+1)*i) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (by omega : 2∣u+1) _) _
  exact ⟨2^j*((u+1)*i)-1,by omega,by omega,by omega,by omega⟩

theorem Peak.origin_wide_schedule (h : Peak p p z) (hz : 27≤z) (hi : 0< i)
    (j : Nat) (S : Finset Nat) (f : Nat → Nat) (hu : ∀ r∈S,0<f r)
    (he : (∏ r∈S,f r)*2^j*(p+3*i)≤p*p) :
    (∏ r∈S,Q (f r) (z-1))*Q 2 (i*(z-1))^j<Q p z := by
  have hp := h.pair.left.large
  have hx := Nat.mul_pos hi (by omega : 0<z-1)
  have ht := Nat.le_mul_of_pos_left (z-1) hi
  obtain ⟨u,hu',ho,ha,hb⟩ := odd_above hx (by positivity : 0<p*z)
  obtain ⟨k,hk,ho',hl,hm⟩ := A211384Rounding.origin_wide_schedule hi hu' ho j
  have hn : (k+1)*(z-1)<2^j*(p+3*i)*z := by
    rw [Nat.mul_assoc (2^j)]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hm)
    rw [Nat.mul_assoc (2^j)]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [Nat.mul_assoc,Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
    have := Nat.mul_le_mul_left i (Nat.sub_le z 1)
    omega
  have hf := Finset.prod_pos hu
  have h₁ := Nat.mul_lt_mul_of_pos_left hn hf
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at h₁
  have h₂ := lt_of_lt_of_le h₁ (Nat.mul_le_mul_right _ he)
  have h₃ := h.before.origin_wide_run (by omega : 1<z-1) S f hu hk ho' le_rfl h₂
  have h₄ : k*(z-1)<p*p*z :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hf))) h₂
  have h₅ := Nat.mul_le_mul_right (z-1) hl
  rw [Nat.mul_assoc,Nat.mul_assoc u.succ,Nat.add_mul] at h₅
  have h₆ := h.before.repeat_odd (by omega : 1< i*(z-1)) hu' ho h₅ h₄
  apply lt_of_le_of_lt _ h.loss
  apply Nat.le_of_mul_le_mul_right _ (positive (by positivity : 0<p*z))
  rw [Nat.mul_assoc,quot,←Nat.mul_assoc p p]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _
    (term_mono ha)) h₆)) (le_trans h₃ (term_mono h₂.le))

end A211384Rounding
#print axioms A211384Rounding.origin_wide_schedule
#print axioms A211384Rounding.Peak.origin_wide_schedule
