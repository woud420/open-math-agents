import A211384Track22JointManyTwice

/-!
# Excluding a residue class with any fixed power of two as multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem many_power_three (i : Nat) : ¬3∣2^i := by
  intro hh
  have := ((threePrime.coprime_of_not_dvd (by decide : ¬3∣2)).pow_right i).dvd_of_dvd_mul_left
    (by rw [Nat.mul_one];exact hh : 3∣2^i*1)
  contradiction

theorem AboveTwo.many_power_one (hg : AboveTwo) (b t K : Nat) :
    ∃ m, 1<m ∧ 2∣m ∧ ∀ n d i, ManyNoOne n b t → OffsetEven n b (2^i*d) →
      1<d → 2^i≤K → m∣d-1 → False := by
  obtain ⟨u,hu,hu'⟩ := hg.many_residue b t K
  obtain ⟨v,hv,hv'⟩ := hg.many_one_twice b t
  obtain ⟨r,hr,hr'⟩ := offset_high_multiple (K+2)
  let m := u*(r*v)
  have hm : 1<m := Nat.lt_of_lt_of_le hu (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by omega : 0<r) (by omega : 0<v)))
  refine ⟨m,hm,Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (hr' 2 (by decide) (by omega)) v) u,?_⟩
  intro n d i hs h hd hi hh
  have he := Nat.dvd_trans (Nat.dvd_mul_left (r*v) u) hh
  by_cases ht : i=0
  · rw [ht,Nat.pow_zero,Nat.one_mul] at h
    exact hv' n d hs h hd (Nat.dvd_trans (Nat.dvd_mul_left _ _) he)
  let k := 2^i
  have hk : 1<k := Nat.one_lt_pow ht (by decide)
  have ho : ¬2∣k-1 := by
    have ha := Nat.pow_dvd_pow 2 (by omega : 1≤i)
    rw [Nat.pow_one] at ha
    unfold k;omega
  have hl : k<k*d := Nat.lt_of_le_of_lt (Nat.le_refl _) (by
    simpa using Nat.mul_lt_mul_of_pos_left hd (by omega : 0<k))
  have h₁ := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right u (r*v)) hh) k
  rw [Nat.mul_sub_one] at h₁
  have h₂ := hu' n (k*d) k hs h (by omega) hi (many_power_three _) hl h₁
  have h₃ : k-1∣r := by
    by_cases h₄ : k-1=1
    · rw [h₄];exact Nat.one_dvd _
    exact hr' _ (by omega) (by unfold k;omega)
  have h₄ := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans (Nat.mul_dvd_mul_right h₃ v) he) k
  rw [Nat.mul_sub_one] at h₄
  obtain ⟨j,hj⟩ := h₄
  have h₅ : k*d-1=(k-1)*(1+v*j) := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←hj]
    omega
  have h₆ : 1<1+v*j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k-1)
    rw [Nat.mul_one,←h₅];omega
  have hn : 4*(k*d)<n := h.below
  have hq : OffsetEven n b (k*d-1) := ⟨h.before,by omega,by omega,h₂⟩
  apply hv' n _ hs (hq.part h₅ ho) h₆
  rw [Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_right ..

end A211384Rounding
#print axioms A211384Rounding.many_power_three
#print axioms A211384Rounding.AboveTwo.many_power_one
