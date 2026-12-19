import A211384Track22WidePower

/-!
# Two different factors attaining prime power quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Widest.two_powers (hm : Widest p q z) (h : Peak p q z)
    (hc : ¬IsPrime z) (hu : hasPower (Q p z)) (hv : hasPower (Q q z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) :
    ∃ r s w, IsPrime r ∧ IsPrime s ∧ r≠s ∧ q≤r ∧ p≤s ∧ 1<w ∧ z=r*(s*w) ∧
      Q p (s*w)=Q p z ∧ Q q (r*w)=Q q z ∧
      ¬Q p z∣Q p (r*w) ∧ ¬Q q z∣Q q (s*w) := by
  obtain ⟨_,he,he'⟩ := h.step_resets hz hb hs hf
  obtain ⟨r,x,hr,_,hl,hx,h₁,h₂,_,_,h₃,_⟩ := hm.attained h hc hu he
  obtain ⟨s,y,ht,_,hk,hy,h₄,h₅,_,_,h₆,_⟩ := hm.symm.attained h.symm hc hv he'
  have hr' := hr.large
  have hs' := ht.large
  have hi : r≠s := by
    rintro rfl
    have hh := Nat.mul_left_cancel (by omega : 0<r) (h₁.symm.trans h₄)
    exact h₃ (by rw [hh,h₅];exact Nat.dvd_refl _)
  obtain ⟨w,hw⟩ := (ht.coprime_of_not_dvd (fun hh=>hi
    ((hr.factors _ hh).resolve_left (by omega)).symm)).dvd_of_dvd_mul_left
    (show s∣r*x from ⟨y,h₁.symm.trans h₄⟩)
  subst x
  have ha := h₁.symm.trans h₄
  rw [Nat.mul_left_comm r s] at ha
  have ha' := Nat.mul_left_cancel (by omega : 0<s) ha
  subst y
  have hw' := Nat.pos_of_mul_pos_left (by omega : 0<s*w)
  refine ⟨r,s,w,hr,ht,hi,hl,hk,?_,h₁,h₂,h₅,h₆,h₃⟩
  have : w≠1 := by
    intro hh
    rw [hh,Nat.mul_one] at h₁
    subst z
    exact h.step_loss (by omega) hr ht hb hs hf
  omega

theorem Widest.two_size (hm : Widest p q z) (h : Peak p q z)
    (hc : ¬IsPrime z) (hu : hasPower (Q p z)) (hv : hasPower (Q q z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) : 2*(p*q)≤z := by
  obtain ⟨r,s,w,_,_,_,hr,ht,hw,hz',_⟩ := hm.two_powers h hc hu hv hz hb hs hf
  rw [hz',show r*(s*w)=w*(s*r) by ac_rfl]
  exact Nat.mul_le_mul hw (Nat.mul_le_mul ht hr)

end A211384Rounding
#print axioms A211384Rounding.Widest.two_powers
#print axioms A211384Rounding.Widest.two_size
