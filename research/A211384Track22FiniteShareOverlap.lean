import A211384Track22FiniteShareOrigins
import A211384Track22OriginNinth

/-!
# The two original doubling intervals meet and their complementary factors are coprime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ShareOrigins.coprime (h : ShareOrigins x b r s i j u v)
    (hg : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b) : Nat.Coprime u v := by
  by_contra he
  have hd : Nat.gcd u v≠1 := he
  have hj := h.source.larger
  have := Nat.gcd_pos_of_pos_left v (by omega : 0<u)
  obtain ⟨p,hp,ht⟩ := prime_factor (by omega : 1<Nat.gcd u v)
  obtain ⟨y,hy⟩ := Nat.dvd_trans ht (Nat.gcd_dvd_left ..)
  obtain ⟨z,hz⟩ := Nat.dvd_trans ht (Nat.gcd_dvd_right ..)
  have hp' : p≠2 := by rintro rfl;exact h.source.missing ⟨y,hy⟩
  have h₁ := h.source.base
  have h₂ := h.other.base
  rw [hy,Nat.mul_assoc] at h₁
  rw [hz,Nat.mul_assoc] at h₂
  have h₃ := Nat.mul_left_cancel (by have := hp.large;omega : 0<p) (h₁.symm.trans h₂)
  have hv : Removed 2 x (y*i) := ⟨p,hp,hp',h₁⟩
  have hw := h.different_deletions hg hh hx hn hc hu hv hv (Nat.dvd_mul_left ..)
    (by rw [h₃];exact Nat.dvd_mul_left ..)
  unfold ShareMate at hw
  omega

theorem ShareOrigins.swap (h : ShareOrigins x b r s i j u v) :
    ShareOrigins x b s r j i v u :=
  ⟨h.second,h.first,h.different.symm,h.right,h.left,h.few,h.other,h.source⟩

theorem ShareOrigins.overlap (h : ShareOrigins x b r s i j u v)
    (hp : Nat.Coprime u v) (hg : TieGap n (2*x) c)
    (hx : 6≤x) (hn : x≤n) (hu : a (x-1)<c*residual (Q 2 x) b) : i<2*j := by
  obtain ⟨t,he⟩ := hp.mul_dvd_of_dvd_of_dvd ⟨i,h.source.base⟩ ⟨j,h.other.base⟩
  have ht := Nat.pos_of_mul_pos_left (by omega : 0<u*v*t)
  have h₁ := Nat.mul_left_cancel (by have := h.source.larger;omega : 0<u)
    (h.source.base.symm.trans (he.trans (Nat.mul_assoc ..)))
  have h₂ : j=u*t := Nat.mul_left_cancel (by have := h.other.larger;omega : 0<v)
    (h.other.base.symm.trans (he.trans (by ac_rfl)))
  have hl := h.other.larger
  have hr := h.source.larger
  have ho := h.source.missing
  have hi : 2≤j := Nat.le_trans hr (by rw [h₂];exact Nat.le_mul_of_pos_right u ht)
  have h₃ : x≤j*i := by
    rw [he,h₁,h₂,←Nat.mul_assoc (u*t),Nat.mul_right_comm u t v,Nat.mul_assoc u v t,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ht)
  have h₄ := Nat.mul_le_mul_right i (by omega : 3≤u)
  rw [←h.source.base] at h₄
  by_contra! hh
  have hv := hg.single (by decide : 1<2) hi (by omega : i<n) hh
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ h₃)
  have ha := h.cost (by omega) hu
  rw [Nat.mul_comm c,Nat.mul_assoc] at ha
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ hv)
    (by rw [quot];exact term_mono (by omega))) ha

end A211384Rounding
#print axioms A211384Rounding.ShareOrigins.coprime
#print axioms A211384Rounding.ShareOrigins.swap
#print axioms A211384Rounding.ShareOrigins.overlap
