import A211384Track22OffsetLEvenOdd

/-!
# A long chain of reset quotients forces a large divisor congruent to one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_smooth_step (hp : IsPrime p) (ht : p≤m) (hq : Smooth q (m+1)) :
    Smooth (p*q) (m+1) := by
  intro r hr hd
  by_cases he : r∣p
  · have := Nat.le_of_dvd (by have := hp.large;omega : 0<p) he
    omega
  exact hq r hr ((hr.coprime_of_not_dvd he).dvd_of_dvd_mul_left hd)

/-- An enlarged modulus absorbs all shared small divisors of the multiplier. -/
theorem offset_smooth_cancel (hm : 1<m) (hx : 0<x)
    (hs : ∀ d, d∣x → Smooth d (m+1) → d≤t) (he : m^(t+1)∣x*y) :
    m∣y := by
  induction t generalizing x with
  | zero =>
    have hh : Smooth 1 (m+1) := fun p hp hd => by
      have := Nat.dvd_one.mp hd
      omega
    have := hs 1 (Nat.one_dvd _) hh
    omega
  | succ t ih =>
    by_cases hf : Nat.Coprime m x
    · have hh := Nat.pow_dvd_pow m (by omega : 1≤t+1+1)
      rw [Nat.pow_one] at hh
      exact hf.dvd_of_dvd_mul_left (Nat.dvd_trans hh he)
    have hg := Nat.gcd_pos_of_pos_right m hx
    have h₀ : 1<Nat.gcd m x := by
      rw [Nat.coprime_iff_gcd_eq_one] at hf
      omega
    obtain ⟨p,hp,hd⟩ := prime_factor h₀
    have h₁ := Nat.dvd_trans hd (Nat.gcd_dvd_left m x)
    obtain ⟨u,hu⟩ := Nat.dvd_trans hd (Nat.gcd_dvd_right m x)
    have h₂ := Nat.pos_of_mul_pos_left (hu ▸ hx : 0<p*u)
    have h₃ := Nat.le_of_dvd (by omega : 0<m) h₁
    refine ih h₂ ?_ ?_
    · intro d hv h₄
      have h₅ := hs _ (by rw [hu];exact Nat.mul_dvd_mul_left p hv)
        (offset_smooth_step hp h₃ h₄)
      have := lt_index hp.large (Nat.pos_of_dvd_of_pos hv h₂)
      omega
    rw [hu,Nat.mul_assoc,Nat.pow_succ'] at he
    exact Nat.dvd_of_mul_dvd_mul_left (by have := hp.large;omega : 0<p)
      (Nat.dvd_trans (Nat.mul_dvd_mul_right h₁ _) he)

theorem offset_same_mod (_hx : x≤y) (he : x%m=y%m) : m∣y-x := by
  have ha := Nat.dvd_sub_mod (n:=m) x
  have hb := Nat.dvd_sub_mod (n:=m) y
  rw [←he] at hb
  have := Nat.mod_le x m
  rw [show y-x=y-x%m-(x-x%m) by omega]
  exact Nat.dvd_sub hb ha

theorem AboveTwo.offset_reset_ratio (hg : AboveTwo) (b c t m : Nat) (hm : 1<m) :
    ∃ w, ∀ n x, OffsetNoOdd n b c t → OffsetEvenReset n b x → w≤x → ∃ d, 1<d ∧ d∣x ∧ m∣d-1 := by
  obtain ⟨u,hu⟩ := hg.offset_smooth_bound b (m+1)
  obtain ⟨w,hw⟩ := hg.offset_reset_chain b c t (m^(u+1))
  refine ⟨w,?_⟩
  intro n x hs h hx
  obtain ⟨f,_,hf,hh⟩ := hw n x hs h hx
  obtain ⟨i,j,hi,hj,he⟩ := offset_pigeonhole (fun i => f i % (m^(u+1))) _
    (fun _ => Nat.mod_lt _ (Nat.pow_pos (by omega : 0<m)))
  obtain ⟨hl,d,hd⟩ := hh i j hi hj
  obtain ⟨hv,ht⟩ := hf j hj
  have h₁ := offset_same_mod (Nat.le_of_lt hl) he.symm
  have h₂ : m^(u+1)∣f j*(d-1) := by rw [Nat.mul_sub_one,←hd];exact h₁
  have h₃ : 1<d := Nat.lt_of_mul_lt_mul_left (a:=f j) (by rw [Nat.mul_one,←hd];exact hl)
  have h₄ : d∣x := Nat.dvd_trans (by rw [hd];exact Nat.dvd_mul_left ..) (hf i (by omega)).2
  have h₅ := h.1.below
  have h₆ := h.1.pos
  refine ⟨d,h₃,h₄,offset_smooth_cancel hm hv ?_ h₂⟩
  intro y hy hz
  exact hu n _ y h.1.before (by omega) (by omega) h.1.low
    (Nat.dvd_trans (Nat.dvd_trans hy ht) (Nat.dvd_mul_left ..)) hz

end A211384Rounding
#print axioms A211384Rounding.offset_smooth_step
#print axioms A211384Rounding.offset_smooth_cancel
#print axioms A211384Rounding.offset_same_mod
#print axioms A211384Rounding.AboveTwo.offset_reset_ratio
