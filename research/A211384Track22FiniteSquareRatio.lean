import A211384Track22FiniteSquareGain

/-!
# A quotient obstruction to small rational multiples of fixed powers

Write X = a(p), E = a(q) and K = Q₂(q−1), where p+1 = 2q.
A unit step at p² gives a(p²) ≡ 1 modulo E. On the other hand
X ≡ −(K (E−a(q−1))−1) modulo E. The two squares allow either parity
of the exponent. Coprimality excludes equality of the small representatives.
-/
namespace A211384Rounding

variable {p q m e u v k x y z c s t b d : Nat}

private theorem residue_pair (hk : x+z=k*e) : x^2 ≡ z^2 [MOD e] := by
  have hh : x+z ≡ 0 [MOD e] := Nat.modEq_zero_iff_dvd.mpr
    (by rw [hk];exact Nat.dvd_mul_left ..)
  have hl := hh.mul_right x
  have hr := hh.mul_left z
  rw [Nat.add_mul,Nat.zero_mul,←Nat.pow_two] at hl
  rw [Nat.mul_add,Nat.mul_zero,Nat.add_comm,←Nat.pow_two] at hr
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hl.trans hr.symm)

private theorem rational_residue (hk : x+z=k*e) (hx : Nat.Coprime x k)
    (hy : Nat.Coprime x e) (hz : 1<z) (hu : 0<u) (hm : 0<m)
    (hr : y ≡ 1 [MOD e]) (ha : y*v=u*x^m)
    (h₁ : (u*z^m)^2<e) (h₂ : v^2<e) : False := by
  have hp : (u*x^m)^2 ≡ v^2 [MOD e] := by
    rw [←ha]
    have := (hr.mul_right v).pow 2
    rwa [Nat.one_mul] at this
  have hq : (u*x^m)^2 ≡ (u*z^m)^2 [MOD e] := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm m 2,
      Nat.pow_mul,Nat.pow_mul]
    exact ((residue_pair hk).pow m).mul_left _
  have hv := Nat.pow_left_inj (by decide : (2:Nat)≠0) |>.mp
    ((hq.symm.trans hp).eq_of_lt_of_lt h₁ h₂)
  rw [←hv,Nat.mul_left_comm] at ha
  have hd : z^m ∣ x^m := ⟨y,by rw [←Nat.eq_of_mul_eq_mul_left hu ha,Nat.mul_comm]⟩
  have hc : Nat.Coprime x z := Nat.coprime_self_add_right.mp
    (show Nat.Coprime x (x+z) by rw [hk];exact hx.mul_right hy)
  have hb := (hc.symm.pow m m).eq_one_of_dvd hd
  have := Nat.le_self_pow (by omega : m≠0) z
  omega

private theorem pair_index (hp : 3≤p) (he : p+1=2*q) : q ∣ p*p-1 := by
  have hh : p*p-1=(p-1)*(p+1) := by
    have := lt_index (by omega : 1<p) (by omega : 0<p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul];omega
  rw [hh,he]
  exact Nat.dvd_trans (Nat.dvd_mul_left q 2) (Nat.dvd_mul_left ..)

private theorem square_residues (hp : 3≤p) (ht : Nat.Prime p) (he : p+1=2*q)
    (hk : 2<Q 2 (q-1)) (ha : a (p*p)=a (p*p-1)+1) :
    let z := Q 2 (q-1)*(a q-a (q-1))-1
    1<z ∧ a p+z=Q 2 (q-1)*a q ∧ (a p).Coprime (Q 2 (q-1)) ∧
      (a p).Coprime (a q) ∧ a (p*p) ≡ 1 [MOD a q] := by
  intro z
  have hh := divides (pair_index hp he)
  have hs := prime_step (prime_iff.mpr ht) hp
  have hd : Q 2 (q-1)*a (q-1)=a (p-1) := by rw [quot,show p-1=2*(q-1) by omega]
  have hf : 0<a q-a (q-1) := by have := gap (by omega : q-1≤q);omega
  have hl := Nat.le_mul_of_pos_right (Q 2 (q-1)) hf
  have h₁ : (a p).Coprime (a (p-1)) := by rw [hs];simp
  have h₂ : (a (p*p)).Coprime (a (p*p-1)) := by rw [ha];simp
  have h₃ := (h₂.of_dvd_left (divides (Nat.dvd_mul_left p p))).of_dvd_right hh
  have h₄ := (Nat.modEq_zero_iff_dvd.mpr hh).add_right 1
  rw [Nat.zero_add,←ha] at h₄
  refine ⟨by unfold z;omega,?_,h₁.of_dvd_right ⟨_,hd.symm⟩,h₃,h₄⟩
  unfold z
  rw [Nat.mul_sub_left_distrib,hd]
  rw [Nat.mul_sub_left_distrib,hd] at hl
  omega

theorem square_ratio_test (hp : 3≤p) (ht : Nat.Prime p) (he : p+1=2*q)
    (hk : 2<Q 2 (q-1)) (ha : a (p*p)=a (p*p-1)+1)
    (hu : 0<u) (hm : 0<m) (hr : a (p*p)*v=u*a p^m) :
    a q≤(u*(Q 2 (q-1)*(a q-a (q-1))-1)^m)^2 ∨ a q≤v^2 := by
  obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := square_residues hp ht he hk ha
  by_cases hf : a q≤v^2
  · exact .inr hf
  exact .inl (Nat.le_of_not_lt fun h =>
    rational_residue h₁ h₂ h₃ hz hu hm h₄ hr h (by omega))

private theorem ratio_threshold (hb : 1<b) (hu : u≤b) (hv : v≤b)
    (hk : Q 2 (q-1)≤b) (hg : a q-a (q-1)≤b)
    (hm : m≤d)
    (ht : a q≤(u*(Q 2 (q-1)*(a q-a (q-1))-1)^m)^2 ∨ a q≤v^2) :
    a q ≤ (b*((b*b)^d))^2 := by
  have hh := Nat.mul_le_mul hk hg
  have h₀ : 0<b*b := Nat.mul_pos (by omega) (by omega)
  have h₁ := Nat.pow_le_pow_right h₀ hm
  have h₂ := Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le _ 1) hh) m
  rcases ht with ht|ht
  · exact Nat.le_trans ht (Nat.pow_le_pow_left (Nat.mul_le_mul hu (Nat.le_trans h₂ h₁)) 2)
  exact Nat.le_trans ht (Nat.pow_le_pow_left
    (Nat.le_trans hv (Nat.le_mul_of_pos_right _ (Nat.pow_pos h₀))) 2)

private theorem ratio_height (hp : 3≤p) (ht : Nat.Prime p) (he : p+1=2*q)
    (hh : a (p*p)=a (p*p-1)+1) (hk : 2<Q 2 (q-1))
    (hu : 0<u) (hv : 0<v) (hm : 0<m) (hd : m≤d) (hr : a (p*p)*v=u*a p^m)
    (h₁ : u≤b) (h₂ : v≤b) (h₃ : Q 2 (q-1)≤b) (h₄ : a q-a (q-1)≤b) :
    a (p*p)≤b^(1+(1+(1+2*d)*2)*d) := by
  have hb : 1<b := by omega
  have h₅ := ratio_threshold hb h₁ h₂ h₃ h₄ hd (square_ratio_test hp ht he hk hh hu hm hr)
  have h₆ : a p≤Q 2 (q-1)*a q := by
    obtain ⟨_,h,_,_,_⟩ := square_residues hp ht he hk hh
    omega
  have h₇ := Nat.le_trans h₆ (Nat.mul_le_mul h₃ h₅)
  have h₈ := Nat.pow_le_pow_right (positive (by omega : 0<p)) hd
  have h₉ := Nat.le_trans (Nat.le_mul_of_pos_right (a (p*p)) hv)
    (Nat.le_trans (Nat.le_of_eq hr) (Nat.mul_le_mul h₁
      (Nat.le_trans h₈ (Nat.pow_le_pow_left h₇ d))))
  rw [Nat.pow_add,Nat.pow_one,Nat.pow_mul,Nat.pow_add,Nat.pow_one,Nat.pow_mul,
    Nat.pow_add,Nat.pow_one,Nat.pow_mul,Nat.pow_two b]
  exact h₉

theorem prior_square_ratio (d s t : Nat) (hs : 0<s) (ht : 0<t) :
    ∃ w, ∀ p q x u v m, w≤p → Nat.Prime p → p+1=2*q → Prior (p*p) →
      a (p*p)=a (p*p-1)+1 → 0<u → 0<v → 0<m → m≤d →
      a (p*p)*v=u*a p^m → 1<x → x≤p →
      (max (Q s x) (Q 2 (q-1)))^t < max (max u v) (a q-a (q-1)) := by
  let j := 1+(1+(1+2*d)*2)*d
  let l := 2*(2*(2*s+1)^(t*j))
  let r := 2*(2*(2*2+1)^(t*j))
  obtain ⟨w₁,h₁⟩ := prior_product_gain 2 s (t*j) (by decide) hs
  obtain ⟨w₂,h₂⟩ := prior_product_gain 2 2 (t*j) (by decide) (by decide)
  obtain ⟨w₃,h₃⟩ := uniform_quotients 2
  refine ⟨w₁+w₂+2*w₃+l+r+8,?_⟩
  intro p q x u v m hp hp' he h hh hu hv hm hd hr hx hx'
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have hk := h₃ _ 2 (q-1) h (by decide) (by omega) (by omega)
  let b := max (Q s x) (Q 2 (q-1))
  have hk' : Q 2 (q-1)≤b^t := Nat.le_trans (le_max_right ..)
    (Nat.le_self_pow (by omega) _)
  apply Nat.lt_of_not_ge
  intro hf
  change max (max u v) (a q-a (q-1))≤b^t at hf
  obtain ⟨huv,hg⟩ := max_le_iff.mp hf
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp huv
  have ha : a (p*p)≤b^(t*j) := by
    rw [Nat.pow_mul];exact ratio_height (by omega) hp' he hh hk hu hv hm hd hr h₄ h₅ hk' hg
  have hb : b^(t*j)*(a p*a p)<a (p*p-1) := by
    rcases max_choice (Q s x) (Q 2 (q-1)) with hv|hv
    · unfold b
      rw [hv]
      exact h₁ _ _ _ _ _ h (by omega) (by omega) hx
        (Nat.mul_le_mul (by omega : l≤p) hx') (by omega) (by omega)
    unfold b
    rw [hv]
    exact h₂ _ _ _ _ _ h (by omega) (by omega) (by omega : 1<q-1)
      (Nat.mul_le_mul (by omega : r≤p) (by omega : q-1≤p)) (by omega) (by omega)
  have hh' := positive (by omega : 0<p)
  exact Nat.not_lt_of_le (Nat.le_trans ha (Nat.le_mul_of_pos_right _ (Nat.mul_pos hh' hh')))
    (Nat.lt_trans hb (by omega))

theorem prior_pair_exponent (d : Nat) :
    ∃ w, ∀ p q m, w≤p → Nat.Prime p → Nat.Prime q → p+1=2*q →
      Prior (p*p) → a (p*p)=a (p*p-1)+1 → a (p*p)=a p^m → d<m := by
  obtain ⟨w,hw⟩ := prior_square_ratio d 2 1 (by decide) (by decide)
  refine ⟨w+8,?_⟩
  intro p q m hp hp' hq he h hh hr
  have hm : 0<m := by
    have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
    have h₁ := above (by omega : 1<p*p)
    by_contra! h₂
    rw [show m=0 by omega,Nat.pow_zero] at hr
    omega
  apply Nat.lt_of_not_ge
  intro hd
  have h₁ := hw p q (q-1) 1 1 m (by omega) hp' he h hh (by decide) (by decide)
    hm hd (by simpa using hr) (by omega) (by omega)
  have h₂ := prime_step (prime_iff.mpr hq) (by omega)
  have h₃ := q_pos (by decide : 0<2) (by omega : 0<q-1)
  rw [Nat.pow_one] at h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.square_ratio_test
#print axioms A211384Rounding.prior_square_ratio
#print axioms A211384Rounding.prior_pair_exponent
