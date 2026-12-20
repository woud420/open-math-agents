import A211384Track22FiniteDoubling

/-!
# Products with arbitrary fixed powers of an earlier quotient

Before the first decrease, a product of two large terms fits below a
term at any fixed fraction of the product of their indices, even with
the extra factor Q u m ^ r. The quotient base m may itself be as large
as a fixed positive fraction of the product of the indices.
-/
namespace A211384Rounding

variable {n x y z p q t u v r m c : Nat}

private theorem rectangle_indices (hz : 1<z) (hp : 2*z≤p) (hq : 2*z≤q) :
    ∃ i j, 0 < i ∧ 0 < j ∧ ¬2∣i ∧ p ≤ i*z ∧ q ≤ j*z ∧ z*(i*(j*z))≤4*(p*q) := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := offset_odd_ceil (by omega : 0<p) (by omega : 0<z)
  obtain ⟨j,hj,_,h₃,h₄⟩ := offset_odd_ceil (by omega : 0<q) (by omega : 0<z)
  have hh := Nat.mul_le_mul (show i*z≤2*p by omega) (show j*z≤2*q by omega)
  rw [Nat.mul_mul_mul_comm 2 p 2 q,show i*z*(j*z)=z*(i*(j*z)) by ac_rfl] at hh
  exact ⟨i,j,hi,hj,ho,h₁,h₃,hh⟩

private theorem rectangle_room (hc : 0<c) (hv : 0<v) (ht : 16*(c*v)*t≤4*(p*q))
    (hm : 2*(c*v)*m≤p*q) (hy : p*q≤c*y) :
    2*t≤v*(2*t+m) ∧ v*(2*t+m)≤y := by
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hv),?_⟩
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm _ 2]
  rw [Nat.mul_assoc 16] at ht
  rw [Nat.mul_assoc 2] at hm
  omega

theorem prior_product_gain (c u r : Nat) (hc : 0<c) (hu : 0<u) :
    ∃ w, ∀ n p q m y, Prior n → w≤p → w≤q → 1<m →
      2*(c*(2*u+1)^r)*m≤p*q → p*q≤c*y → y<n →
      Q u m^r*(a p*a q)<a y := by
  let v := (2*u+1)^r
  let z := 16*(c*v)
  have hv : 0<v := Nat.pow_pos (by omega)
  have hz : 1<z := by have := Nat.mul_pos hc hv;unfold z;omega
  obtain ⟨w,hw⟩ := uniform_quotients (a z)
  refine ⟨w+2*z,?_⟩
  intro n p q m y h hp hq hm hl hy hn
  obtain ⟨i,j,hi,hj,ho,h₁,h₂,ht⟩ := rectangle_indices hz
    (by omega : 2*z≤p) (by omega : 2*z≤q)
  let t := i*(j*z)
  have h₃ : p≤t := by
    have hi' := Nat.mul_le_mul_left i (Nat.le_mul_of_pos_left z hj)
    exact Nat.le_trans h₁ hi'
  obtain ⟨h₄,h₅⟩ := rectangle_room hc hv (t:=t) ht hl hy
  have h₆ : 2*t<n := Nat.lt_of_le_of_lt (Nat.le_trans h₄ h₅) hn
  have h₇ : a p*a q≤a t*a z := Nat.le_trans
    (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
    (h.product hi hj hz (.inl ho) (by change t<n;omega))
  have h₈ := Nat.mul_lt_mul_of_pos_right (hw n 2 t h (by decide) (by omega) h₆)
    (positive (by omega : 0<t))
  rw [quot,Nat.mul_comm (a z)] at h₈
  have h₉ := h.tri_shift (u:=2*u+1) (m:=r) (by omega) (by omega)
    hm (by omega : 0<2*t) h₅ hn
  have h₁₀ : Q u m≤Q (2*u+1) m := by
    have := quotient_spacing (by omega : 0<m) hu (by omega : u≤2*u+1)
    omega
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h₇ h₈)
    (Nat.pow_pos (q_pos hu (by omega : 0<m)) (n:=r)))
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁₀ r)) h₉)

theorem prior_square_gain (u r : Nat) (hu : 0<u) :
    ∃ w, ∀ p m, w≤p → Nat.Prime p → Prior (p*p) → 1<m →
      2*(2*(2*u+1)^r)*m≤p*p →
      a (p*p)=a (p*p-1)+1 →
      ∃ b, Q u m^r<b ∧ a (p*p)=a p*(a (p-1)*b+1) ∧
        a (p*p-1)=a (p-1)*(a p*b+1) := by
  obtain ⟨w,hw⟩ := prior_product_gain 2 u r (by decide) hu
  refine ⟨w+3,?_⟩
  intro p m hp ht h hm hi he
  have hs := prime_step (prime_iff.mpr ht) (by omega)
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := gap (by omega : p≤p*p)
  have h₂ : p-1∣p*p-1 := ⟨p+1,by rw [Nat.mul_add,Nat.mul_one,
    Nat.mul_sub_right_distrib,Nat.one_mul]; omega⟩
  have h₃ : (a p).Coprime (a (p-1)) := by rw [hs];simp
  have h₄ := h₃.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub (divides (Nat.dvd_mul_left p p)) (Nat.dvd_refl _))
    (show a (p-1)∣a (p*p)-a p by
      rw [he,hs,Nat.add_sub_add_right];exact Nat.dvd_sub (divides h₂) (Nat.dvd_refl _))
  obtain ⟨b,hb⟩ := h₄
  have h₅ : a (p*p)=a p*(a (p-1)*b+1) := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←hb];omega
  have h₆ : a (p*p-1)=a (p-1)*(a p*b+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,←Nat.mul_assoc,←hb];omega
  refine ⟨b,?_,h₅,h₆⟩
  have h₇ := hw _ _ _ _ (p*p-1) h (by omega) (by omega) hm hi (by omega) (by omega)
  have h₈ : 0<Q u m^r := Nat.pow_pos (q_pos hu (by omega))
  apply Nat.lt_of_not_ge
  intro hf
  have h₉ := Nat.mul_le_mul_left (a p) (Nat.mul_le_mul_left (a (p-1)) hf)
  have h₁₀ := Nat.le_mul_of_pos_right (a p) h₈
  have h₁₁ : Q u m^r*(a p*a p)=a p*(a (p-1)*Q u m^r)+a p*Q u m^r := by
    rw [Nat.mul_comm (Q u m^r),Nat.mul_assoc]
    conv => lhs; arg 2; arg 1; rw [hs]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  rw [h₁₁] at h₇
  rw [Nat.mul_add,Nat.mul_one] at h₅
  omega

end A211384Rounding
#print axioms A211384Rounding.prior_product_gain
#print axioms A211384Rounding.prior_square_gain
