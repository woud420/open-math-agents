import A211384Track22OffsetLEvenWindow

/-!
# An excluded congruence for low indices with a bounded cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_small_residue (h : x=k*d) (_hk : 0<k) (hm : m∣d-1) (hd : 1<d)
    (hu : u∣m) (hv : u∣x-j) (hj : j≤k) : u∣k-j := by
  have h₀ := Nat.dvd_trans hu hm
  have h₁ := Nat.dvd_mul_left_of_dvd h₀ k
  rw [Nat.mul_sub_one,←h] at h₁
  have hx := Nat.le_mul_of_pos_right k (by omega : 0<d)
  have := Nat.dvd_sub hv h₁
  rwa [show x-j-(x-k)=k-j by omega] at this

theorem AboveTwo.offset_variable_congruence (hg : AboveTwo) (f : Nat → Nat)
    (b t U : Nat) :
    ∃ m, 1<m ∧ 2∣m ∧ ∀ n d k, OffsetCap n (oddPrice f b 3) t f → Prior n → 1<d → m∣d-1 →
      0<k → k≤U → 2*(k*d)<n → Q 2 (k*d)≤b → False := by
  obtain ⟨u,hu⟩ := hg.offset_variable_window f b t
  obtain ⟨w,hw⟩ := hg.offset_reset_floor (oddPrice f b 3) (f (oddPrice f b 3)) t (U+4)
  obtain ⟨v,hv⟩ := hg.two_power_bound (oddPrice f b 3)
  obtain ⟨r,hr,hr'⟩ := offset_high_multiple (w+u+2*U+20)
  let m := r*2^(v+1)
  have hm : 1<m ∧ 2∣m ∧ 2^v∣m ∧ r∣m := by
    have hd := Nat.pow_dvd_pow 2 (by omega : 1≤v+1)
    rw [Nat.pow_one] at hd
    have h₀ := Nat.le_mul_of_pos_right r (Nat.pow_pos (by decide : 0<2) (n:=v+1))
    exact ⟨by unfold m;omega,Nat.dvd_mul_left_of_dvd hd _,
      Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by omega : v≤v+1)) _,Nat.dvd_mul_right ..⟩
  refine ⟨m,hm.1,hm.2.1,?_⟩
  intro n d k hs h hd hh hk hk' hn hc
  have hx := Nat.le_of_dvd (by omega : 0<d-1) hh
  have hy := Nat.le_of_dvd (by omega : 0<m) hm.2.2.2
  have hz := Nat.le_of_dvd (by omega : 0<r) (hr' _ (by omega : 1<w+u+2*U+20) (Nat.le_refl _))
  have hl := Nat.le_mul_of_pos_left d hk
  obtain ⟨y,ha,hb,he⟩ := hu n _ hs h (by omega) hn hc
  obtain ⟨z,hz₀,hz₁,hz₂⟩ := hw n y (hs _ (Nat.le_refl _)) he (by omega)
  have hz₃ := Nat.dvd_trans (hr' _ (by omega : 1<z) (by omega)) hm.2.2.2
  have hz₄ := Nat.dvd_mul_left_of_dvd hz₂ 2
  let j := k*d-2*y
  have hj : j≤3 ∧ k*d-j=2*y ∧ 2∣k*d-j := by unfold j;omega
  have hh' : k*d-j=2*y := hj.2.1
  by_cases hi : j=k
  · have h₁ := Nat.dvd_trans hm.2.2.1 hh
    have h₂ := Nat.dvd_mul_left_of_dvd h₁ k
    rw [Nat.mul_sub_one,show k*d-k=2*y by omega] at h₂
    have := hv n _ v h (by omega) (by omega) he.1.low h₂
    omega
  by_cases hj' : j<k
  · have := offset_small_residue rfl hk hh hd hz₃ (by rw [hh'];exact hz₄) (Nat.le_of_lt hj')
    have := Nat.le_of_dvd (by omega : 0<k-j) this
    omega
  have h₁ := Nat.dvd_trans hz₃ hh
  have h₂ := Nat.dvd_mul_left_of_dvd h₁ k
  rw [Nat.mul_sub_one] at h₂
  have h₃ := Nat.dvd_sub h₂ hz₄
  rw [show k*d-k-2*y=j-k by omega] at h₃
  have := Nat.le_of_dvd (by omega : 0<j-k) h₃
  omega

theorem AboveTwo.offset_wide_congruence {C : Nat} (hg : AboveTwo) (hC : 2≤C)
    (b t U : Nat) :
    ∃ m, 1<m ∧ 2∣m ∧ ∀ n d k, OffsetNoOdd n (C^3*b) C t → Prior n → 1<d → m∣d-1 →
      0<k → k≤U → 2*(k*d)<n → Q 2 (k*d)≤b → False := by
  have hh := hg.offset_variable_congruence (fun _ => C) b t U
  rw [oddPrice_fixed hC] at hh
  obtain ⟨m,hm,ho,he⟩ := hh
  exact ⟨m,hm,ho,fun n d k hs => he n d k hs.fixed⟩

theorem AboveTwo.offset_even_congruence (hg : AboveTwo) (hs : OffsetOddStop (8*b) 2 t)
    (U : Nat) :
    ∃ m, 1<m ∧ 2∣m ∧ ∀ n d k, Prior n → 1<d → m∣d-1 →
      0<k → k≤U → 2*(k*d)<n → Q 2 (k*d)≤b → False :=
  by
    obtain ⟨m,hm,ho,hh⟩ := hg.offset_wide_congruence (C:=2) (by decide) b t U
    exact ⟨m,hm,ho,fun n d k h => hh n d k (fun y => hs n y h) h⟩

end A211384Rounding
#print axioms A211384Rounding.offset_small_residue
#print axioms A211384Rounding.AboveTwo.offset_wide_congruence
#print axioms A211384Rounding.AboveTwo.offset_even_congruence
#print axioms A211384Rounding.AboveTwo.offset_variable_congruence
