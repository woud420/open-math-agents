import A211384BridgeDenominator

/-!
# Two approximate linear factors for a reduced denominator

The two signs of the residue produce the same estimates. In both,
tu is within δR of δ³H and FR is within δs+u of cH.
-/

namespace A211384Bridge
set_option maxHeartbeats 2100000

variable {H X F G s t δ m : ℕ}

private theorem no_equal (hh : 2*m^3 < H) (hd : 0 < δ) (ht : 0 < t) (hs : 0 < s)
    (hd' : δ ≤ m) (hs' : s ≤ m) :
    δ^3*H+δ*t*s+δ*t*s*H ≠ δ^2*t*G*H := by
  intro he
  have hp : 0 < m := hs.trans_le hs'
  have h : s < δ*G := by
    by_contra! h
    linarith only [he,Nat.mul_le_mul_left (δ*t*H) h,show 0 < δ*t*s by positivity,
      Nat.zero_le (δ^3*H)]
  have h₁ : δ^2*H+t*s+t*s*H=δ*t*G*H := by
    apply Nat.eq_of_mul_eq_mul_left hd
    linarith only [he]
  have h₂ : t ≤ 2*m^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    have h₃ := Nat.mul_le_mul_left (t*H) (show s+1 ≤ δ*G by omega)
    have h₄ := Nat.mul_le_mul_left t (show 2*s ≤ H by
      have := Nat.le_self_pow (by decide : 3≠0) m;omega)
    linarith only [h₁,h₃,h₄,Nat.mul_le_mul_right H (Nat.pow_le_pow_left hd' 2)]
  have h₃ : H ∣ t*s := by
    apply (Nat.dvd_add_right (show H ∣ δ^2*H+t*s*H from
      dvd_add (dvd_mul_left ..) (dvd_mul_left ..))).mp
    rw [add_right_comm,h₁]
    exact dvd_mul_left ..
  have h₄ := Nat.le_of_dvd (Nat.mul_pos ht hs) h₃
  linarith only [h₄,hh,Nat.mul_le_mul h₂ hs']

private theorem differ (he : δ^3*H+δ*t*s+δ*t*s*H ≡ δ^2*t*G*H [MOD t*F+δ])
    (hd : 0 < δ) (ht : 0 < t) (hs : 0 < s)
    (hd' : δ ≤ m) (hs' : s ≤ m) (hf : 12*m^3 ≤ F) (hx : 4*m^3*H < t*F) :
    δ*G ≠ s := by
  intro h
  have h₁ : δ^2*t*G*H=δ*t*s*H := by rw [←h];ring
  rw [h₁] at he
  have h₂ := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (δ*t*s*H))
    (show δ^3*H+δ*t*s+δ*t*s*H ≡ 0+δ*t*s*H [MOD t*F+δ] by simpa using he)
  have h₃ := Nat.le_of_dvd (show 0 < δ^3*H+δ*t*s by positivity)
    (Nat.modEq_zero_iff_dvd.mp h₂)
  have hm : 0 < m := hs.trans_le hs'
  have h₄ : δ*s ≤ m^3 := (Nat.mul_le_mul hd' hs').trans (by
    rw [←sq]; exact Nat.pow_le_pow_right hm (by decide))
  linarith only [h₃,hx,Nat.mul_le_mul_left t (show 4*(δ*s) ≤ F by omega),
    Nat.mul_le_mul_right H (Nat.pow_le_pow_left hd' 3),hd,Nat.zero_le (m^3*H)]

private theorem modulus_size {R : ℕ} (hh : 2*m^3 < H)
    (ht : 0 < t) (hs : 0 < s) (hd' : δ ≤ m) (hs' : s ≤ m) (hg' : G ≤ m)
    (hf : 12*m^3 ≤ F)
    (h : (t*F+δ)*R ≤ δ^3*H+δ*t*s+δ*t*s*H ∨
      (t*F+δ)*R ≤ δ^2*t*G*H) :
    F*R ≤ 3*m^3*H ∧ R < H := by
  have hm : 0 < m := hs.trans_le hs'
  have h₁ : F*R ≤ 3*m^3*H := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rcases h with h|h
    · have h₂ : δ*s ≤ m^3 := (Nat.mul_le_mul hd' hs').trans (by
        rw [←sq]; exact Nat.pow_le_pow_right hm (by decide))
      linarith only [h,Nat.mul_le_mul_right H (Nat.pow_le_pow_left hd' 3),
        Nat.mul_le_mul_left (m^3*H) (show 1 ≤ t by omega),
        Nat.mul_le_mul_left (δ*t*s) (show 1 ≤ H by omega),
        Nat.mul_le_mul_left (t*H) h₂,Nat.zero_le (δ*R)]
    have h₂ : δ^2*G ≤ m^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hd' 2) hg'
    linarith only [h,Nat.mul_le_mul_right (t*H) h₂,Nat.zero_le (δ*R),
      Nat.zero_le (t*m^3*H)]
  refine ⟨h₁,?_⟩
  by_contra! h
  have : 0<H := by omega
  linarith only [h₁,Nat.mul_le_mul hf h,show 0 < m^3*H by positivity]

theorem denominator_linear
    (he : δ^3*H+δ*t*s+δ*t*s*H ≡ δ^2*t*G*H [MOD t*F+δ])
    (hh : 2*m^3 < H) (hd : 0 < δ) (ht : 0 < t) (hs : 0 < s)
    (hd' : δ ≤ m) (hs' : s ≤ m) (hg' : G ≤ m)
    (hf : 12*m^3 ≤ F) (hx : 4*m^3*H < t*F) :
    ∃ R u c : ℕ, 0 < R ∧ 0 < u ∧ 0 < c ∧ c ≤ m^3 ∧ F*R ≤ 3*m^3*H ∧ t*u ≤ 2*m^3*H ∧
      t*u ≤ δ^3*H+m*R ∧ δ^3*H ≤ t*u+m*R ∧
      F*R ≤ c*H+(m^2+u) ∧ c*H ≤ F*R+(m^2+u) := by
  have hm : 0 < m := hs.trans_le hs'
  have h₀ := no_equal (G:=G) hh hd ht hs hd' hs'
  have h₁ := differ he hd ht hs hd' hs' hf hx
  have h₂ : δ*s ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul hd' hs'
  have h₃ := Nat.mul_le_mul_right H (Nat.pow_le_pow_left hd' 3)
  have h₄ : m ≤ m^3 := Nat.le_self_pow (by decide) _
  rcases lt_or_gt_of_ne h₀ with h|h
  · have h₅ : s < δ*G := by
      by_contra! h₅
      linarith only [h,Nat.mul_le_mul_left (δ*t*H) h₅,Nat.zero_le (δ^3*H),Nat.zero_le (δ*t*s)]
    obtain ⟨R,hR⟩ := (Nat.modEq_iff_dvd' h.le).mp he
    have hr := Nat.pos_of_mul_pos_left (hR ▸ Nat.sub_pos_of_lt h : 0 < (t*F+δ)*R)
    have h₆ : (t*F+δ)*R + (δ^3*H+δ*t*s+δ*t*s*H) = δ^2*t*G*H := by omega
    have hb := modulus_size hh ht hs hd' hs' hg' hf (.inr (by omega : (t*F+δ)*R ≤ δ^2*t*G*H))
    let c := δ*(δ*G-s)
    have hc : 0 < c := Nat.mul_pos hd (Nat.sub_pos_of_lt h₅)
    have hc' : c ≤ m^3 := by
      unfold c
      rw [pow_succ',sq]
      exact Nat.mul_le_mul hd' ((Nat.sub_le ..).trans (Nat.mul_le_mul hd' hg'))
    have h₇ : t*(F*R+δ*s)+(δ^3*H+δ*R)=t*(c*H) := by
      unfold c
      linarith only [h₆,congrArg (fun x => t*δ*H*x) (Nat.sub_add_cancel h₅.le)]
    have h₈ : F*R+δ*s < c*H := by
      apply Nat.lt_of_mul_lt_mul_left (a:=t)
      have : 0 < δ^3*H+δ*R := by positivity
      omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h₈.le
    have h₉ : t*u=δ^3*H+δ*R := by linarith only [h₇,congrArg (t*·) hu]
    have h₁₀ := Nat.mul_le_mul_right R hd'
    have h₁₁ := Nat.mul_le_mul h₄ hb.2.le
    exact ⟨R,u,c,hr,by omega,hc,hc',hb.1,by linarith only [h₃,h₉,h₁₀,h₁₁],
      by omega,by omega,by omega,by omega⟩
  have h₅ : δ*G < s := by
    by_contra! h₅
    have h₆ := Nat.mul_le_mul_left (δ*t*H) (show s+1 ≤ δ*G by omega)
    have h₇ := Nat.mul_le_mul_left (δ*t) (show 2*s ≤ H by omega)
    have h₉ := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
      ((Nat.modEq_iff_dvd' h.le).mp he.symm)
    have h₁₀ : t*F+δ+δ^2*t*G*H ≤ δ^3*H+δ*t*s+δ*t*s*H := by omega
    linarith only [h₁₀,hx,h₃,h₆,h₇,Nat.zero_le (δ*t*H),hd,Nat.zero_le (m^3*H)]
  obtain ⟨R,hR⟩ := (Nat.modEq_iff_dvd' h.le).mp he.symm
  have hr := Nat.pos_of_mul_pos_left (hR ▸ Nat.sub_pos_of_lt h : 0 < (t*F+δ)*R)
  have h₆ : (t*F+δ)*R+δ^2*t*G*H=δ^3*H+δ*t*s+δ*t*s*H := by omega
  have hb := modulus_size hh ht hs hd' hs' hg' hf (.inl (by omega : (t*F+δ)*R ≤ δ^3*H+δ*t*s+δ*t*s*H))
  let c := δ*(s-δ*G)
  have hc : 0 < c := Nat.mul_pos hd (Nat.sub_pos_of_lt h₅)
  have hc' : c ≤ m^3 := (Nat.mul_le_mul hd' ((Nat.sub_le ..).trans hs')).trans
    (by rw [←sq]; exact Nat.pow_le_pow_right hm (by decide))
  have h₇ : t*(F*R)+δ*R=t*(c*H+δ*s)+δ^3*H := by
    unfold c
    linarith only [h₆,congrArg (fun x => t*δ*H*x) (Nat.sub_add_cancel h₅.le)]
  have h₈ : c*H+δ*s  <  F*R := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    have := Nat.mul_lt_mul_of_le_of_lt (Nat.le_self_pow (by decide : 3≠0) δ) hb.2 (pow_pos hd 3)
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h₈.le
  have h₉ : t*u+δ*R=δ^3*H := by linarith only [h₇,congrArg (t*·) hu]
  have h₁₀ := Nat.mul_le_mul_right R hd'
  exact ⟨R,u,c,hr,by omega,hc,hc',hb.1,by linarith only [h₃,h₉,Nat.zero_le (δ*R),Nat.zero_le (m^3*H)],
    by omega,by omega,by omega,by omega⟩

end A211384Bridge
