import A211384Track22WideMerge
import A211384Track22FaceSupport

/-!
# Opposite attaining deletions at a base with arbitrary support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.two_attain (h : Peak p q z)
    (hc : ¬IsPrime z) (hu : hasPower (Q p z)) (hv : hasPower (Q q z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) :
    ∃ r s w, IsPrime r ∧ IsPrime s ∧ r≠s ∧ r≠p ∧ s≠q ∧ 1<w ∧ z=r*(s*w) ∧
      Q p (s*w)=Q p z ∧ Q q (r*w)=Q q z ∧
      ¬Q p z∣Q p (r*w) ∧ ¬Q q z∣Q q (s*w) := by
  obtain ⟨_,he,he'⟩ := h.step_resets hz hb hs hf
  obtain ⟨r,x,hr,hl,hx,h₁,h₂,_,_,h₃,_⟩ := h.attain hc hu he
  obtain ⟨s,y,ht,hk,hy,h₄,h₅,_,_,h₆,_⟩ := h.symm.attain hc hv he'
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

theorem Peak.power_compare (h : Peak p q z) (hc : ¬IsPrime z)
    (hu : hasPower (Q p z)) (hv : hasPower (Q q z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) :
    ∃ r s x, IsPrime r ∧ IsPrime s ∧ r≠s ∧ r≠p ∧ s≠q ∧ 1<x ∧ z=r*(s*x) ∧
      Q p (s*x)=Q p z ∧ Q q (r*x)=Q q z ∧
      Q p (q*x)*Q r x≤Q r (s*x)*Q p x ∧
      a (p*(r*x))*a (q*(s*x)) ≤ a z*a (p*q*x) ∧
      (a z*a (p*q*x) ≤ a (p*(r*x))*a (q*(s*x)) → Peak r s (p*q*x)) := by
  obtain ⟨r,s,x,hr,ht,hi,ha,hc',hx,he,h₁,h₂,_⟩ := h.two_attain hc hu hv hz hb hs hf
  subst z
  have hh := wide_increase h hr ht hx hi (by omega) (by omega) h₁ h₂
  exact ⟨r,s,x,hr,ht,hi,ha,hc',hx,rfl,h₁,h₂,Nat.le_trans hh.1 hh.2,
    wide_best h hr ht hx hi (by omega) (by omega) h₁ h₂,
    wide_equal_peak h hr ht hx hi (by omega) (by omega) h₁ h₂⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.two_attain
#print axioms A211384Rounding.Peak.power_compare
