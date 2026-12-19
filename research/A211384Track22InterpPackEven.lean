import A211384Track22InterpPackLimit

/-!
# At most two odd prime deletions and a lower bound on quadrupling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem PackLimit.even (h : PackLimit (2*v)) (hl : 1194≤v) :
    modulus (2*v)≤441*a v := by
  rw [←pitch (by decide : 1<2) (by omega : 0<v)]
  apply Nat.mul_le_mul_right
  by_cases hh : K 2 v∣1
  · have := Nat.le_of_dvd (by decide : 0<1) hh
    omega
  obtain ⟨r,x,hr,ho,he,_⟩ := factor_missing twoPrime (by omega) hh
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hu := pack_low hx (h.small hr ho he)
  have hx' := q_pos (by decide : 0<2) hx
  by_cases hh : K 2 v∣Q 2 x
  · have := Nat.le_of_dvd hx' hh
    omega
  obtain ⟨p,y,hp,hi,hf,hg⟩ := factor_missing twoPrime (by omega) hh
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<p*y)
  have hv := pack_low hy (h.small hp hi hf)
  have hy' := q_pos (by decide : 0<2) hy
  have hd : r≠p := by
    intro hi'
    subst p
    have := Nat.mul_left_cancel (by have := hr.large;omega : 0<r) (he.symm.trans hf)
    apply hg
    rw [this]
    exact residual_dvd ..
  have hs := h.two hl hr ho he hp hi hf hd
  apply Nat.le_trans _ (Nat.mul_le_mul hu hv)
  apply Nat.le_of_dvd (Nat.mul_pos hx' hy')
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,z,hk,_,ht,hw⟩ := factor_missing twoPrime (by omega) hn
  apply hw
  apply Nat.dvd_trans (residual_dvd ..)
  by_cases hh : k=r
  · subst k
    rw [Nat.mul_left_cancel (by have := hr.large;omega : 0<r) (ht.symm.trans he)]
    exact Nat.dvd_mul_right ..
  have hc := hk.coprime_of_not_dvd
    (fun hh'=>hh ((hr.factors k hh').resolve_left (by have := hk.large;omega)))
  have hd' := hc.dvd_of_dvd_mul_left (show k∣r*p from ⟨z,hs.symm.trans ht⟩)
  have := (hp.factors k hd').resolve_left (by have := hk.large;omega)
  subst k
  rw [Nat.mul_left_cancel (by have := hp.large;omega : 0<p) (ht.symm.trans hf)]
  exact Nat.dvd_mul_left ..

theorem Prior.pack_quad (h : Prior n) (hl : 1194≤v) (hn : 4*v<n) :
    571536*a v<a (4*v) := by
  obtain ⟨h₁,h₂,_⟩ := pack_values
  have hg {j k : Nat} (hj : 1<j) (hk : 0<k) (he : 571536*a j<a (3*j))
      (hv : v≤k*j) (hu : 3*(k*j)≤4*v) : 571536*a v<a (4*v) := by
    have hh := h.scale threePrime hj hk (.inl (by decide)) (by omega : 3*(k*j)<n)
    rw [←quot 3 j] at he
    have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
      (Nat.lt_of_mul_lt_mul_right he) hh) (positive (by omega : 0<k*j))
    rw [quot] at ht
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hv))
      (Nat.lt_of_lt_of_le ht (term_mono hu))
  by_cases hh : v≤1592
  · exact hg (by decide : 1<796) (by decide : 0<2) h₁ (by omega) (by omega)
  by_cases hh : v≤1912
  · exact hg (by decide : 1<956) (by decide : 0<2) h₂ (by omega) (by omega)
  exact hg (by decide : 1<796) (by omega : 0<(v+795)/796) h₁ (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.PackLimit.even
#print axioms A211384Rounding.Prior.pack_quad
