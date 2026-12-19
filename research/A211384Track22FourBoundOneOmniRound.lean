import A211384Track22FourBoundOneOmniRate
import A211384Track22FourBoundOneDualPay

/-!
# Separating a good center above the exceptional one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleInter (n b p A t : Nat) extends SingleBaseTwo n b p A t where
  later : ∀ d z y, Removed p A d → Removed p A z → Removed p A y → d<z → z<y →
    (p*z)%3=1 ∨ (p*y)%3=1
  far : ∀ d z y, Removed p A d → Removed p A z → Removed p A y → t≤d → d<z → z<y →
    (p*z)%3≠1 → 6*(p*y)≤A

theorem SpreadTrial.omni_far (f : SpreadTrial n b (p*A) w 0) (h : SingleBaseTwo n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (ht : 4*w*w≤t) (hh : t≤d) (hl : d<z) (hl' : z<y)
    (he : (p*z)%3≠1) : 6*(p*y)≤A := by
  obtain ⟨q,r,u,hq,hr,hq',hr',hu,h₁,h₂,h₃⟩ := hz.common hy h.pos hl'
  have h₄ : A=q*y := by rw [h₃,h₁,h₂];ac_rfl
  have h₅ : A=r*z := by rw [h₃,Nat.mul_comm]
  have h₆ := h.first q ⟨hq,Nat.dvd_mul_left_of_dvd ⟨y,h₄⟩ p⟩
  have h₇ := h.lo
  obtain ⟨s,hs,_,h₈⟩ := hd
  have fixed_cmp {x r d s y : Nat} (hx : 0<x) (he : x=r*d) (hf : x=s*y) (hl : d<y) : s<r := by
    have hs := Nat.pos_of_mul_pos_right (by rw [←hf];exact hx : 0<s*y)
    have := Nat.mul_lt_mul_of_pos_left hl hs
    exact Nat.lt_of_mul_lt_mul_right (by omega : s*d<r*d)
  have h₉ := fixed_cmp h.pos h₈ h₅ hl
  have h₁₀ := fixed_cmp h.pos h₈ h₄ (by omega)
  have h₁₁ := factor_of_other ⟨hs,d,h₈⟩ h₅ hr (by omega)
  have h₁₂ : s∣u := factor_of_other ⟨hs,h₁₁⟩ h₁ hq (by omega)
  have h₁₃ := Nat.le_of_dvd hu h₁₂
  have h₁₄ : 2*w≤u := by
    apply Nat.le_of_not_gt
    intro ha
    have hv := Nat.mul_lt_mul_of_lt_of_le (by omega : r<2*w) (by omega : u≤2*w) (by omega)
    rw [←h₂,←Nat.mul_assoc,show 2*w*2=4*w by omega] at hv
    omega
  have hn := f.large
  have ho : z%3=1 := by
    have := f.unit (Nat.dvd_mul_left_of_dvd hz.dvd p)
    rw [Nat.mul_mod,h.res] at he
    omega
  have : 6*p<q := by
    apply Nat.lt_of_not_ge
    intro hb
    have hj := h.top hz (by have := h.large;omega)
    have hv := Nat.le_mul_of_pos_left A (by omega : 0<p)
    have hm := Nat.le_mul_of_pos_right u (by omega : 0<p)
    have ht := f.multiple (k:=u) (p:=p) (q:=q)
      (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans
        (show u∣z by rw [h₁];exact Nat.dvd_mul_left ..) hz.dvd))
      (by rw [Nat.mul_comm,←h₁];exact Nat.dvd_mul_left_of_dvd hz.dvd p)
      (by rw [Nat.mul_comm,←h₁];have := hz.lt h.pos;omega) (by omega) (by omega)
      (by omega) hb
    rw [Nat.mul_comm,←h₁,ho] at ht
    omega
  rw [h₄,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt this)


theorem SingleInter.extra (f : SingleInter n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (hp : 41≤p) (ht : t≤d) (hi : 0<i) (hl : i*(p*d)≤2*(p*z)) :
    2*(p*z+i+2)≤(p*y-1)/3 := by
  have hv := f.space hz hy h₂ (by omega)
  obtain ⟨q,r,u,hq,hr,hq',hr',hu,he,hf,hg⟩ := hz.common hy f.pos h₂
  have h₃ : A=q*y := by rw [hg,he,hf];ac_rfl
  have h₄ := f.first q ⟨hq,Nat.dvd_mul_left_of_dvd ⟨y,h₃⟩ p⟩
  have h₅ := f.lo
  have h₆ : q∣d := by
    obtain ⟨s,hs,_,hh⟩ := hd
    have h₇ : q<s := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h)
        (Nat.mul_lt_mul_of_pos_left (by omega : d<y) (by omega))
      omega
    exact factor_of_other ⟨hq,y,h₃⟩ hh hs (by omega)
  have h₇ := Nat.le_of_dvd (by have := f.large;omega : 0<d) h₆
  have h₈ : p*z≤q*(p*y-6*(p*z)) := by
    have h₉ : u≤y-6*z := by
      have hs := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc,←he,←hf];exact hv : 6*q*u<r*u)
      have := Nat.mul_le_mul_right u (show 6*q+1≤r from hs)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
      omega
    rw [Nat.mul_left_comm 6,←Nat.mul_sub,Nat.mul_left_comm q p]
    exact Nat.mul_le_mul_left _ (by rw [he];exact Nat.mul_le_mul_left _ (by rwa [←he]))
  have h₉ := Nat.mul_le_mul_left p (show 6*z+1≤y from hv)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at h₉
  have h₁₃ : 41*q≤p*d := by
    exact Nat.mul_le_mul hp h₇
  have ha := Nat.mul_le_mul_left i h₁₃
  rw [Nat.mul_left_comm i 41,Nat.mul_comm i q] at ha
  have hm := Nat.le_mul_of_pos_right q hi
  have h₁₀ : q*(6*(i+2)+1)≤q*(p*y-6*(p*z)) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q 6,Nat.mul_add,Nat.mul_comm q 2]
    omega
  have := Nat.le_of_mul_le_mul_left h₁₀ (by omega)
  omega

theorem SingleInter.close (f : SingleInter n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (hp : 41≤p) (ht : t≤d)
    (he : (p*d)%3=1) (hf : (p*y)%3=1) :
    halfQ (p*d)^2*halfQ (p*z)≤b^6*halfQ (p*y) := by
  have hv := f.space hz hy h₂ (by omega)
  have hv' := f.space hd hz h₁ ht
  have h₃ := Nat.mul_le_mul_left p (show 6*z+1≤y from hv)
  have h₄ := Nat.mul_le_mul_left p (show 6*d+1≤z from hv')
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at h₃ h₄
  have h₅ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have := f.large
  obtain ⟨_,hc,_⟩ := f.part_pair hz.dvd (by omega)
  obtain ⟨_,hg,hn⟩ := f.part_pair hy.dvd (by omega)
  exact f.before.dual_mixed (by omega) (by omega : p*d=3*((p*d-1)/3)+1) (by omega)
    (by omega : p*y=3*((p*y-1)/3)+1) hn (f.third hd ht he) hc
    (f.third hy (by omega) hf) hg (by omega)
    (fun _ hi hl=>f.extra hd hz hy h₁ h₂ hp ht hi hl)

theorem SingleInter.end_range (f : SingleInter n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hl : d<z)
    (ht : t≤d) (he : (p*d)%3=1) :
    halfQ (p*d)^2≤b^4*Q 2 (3*A/5) := by
  have h₀ := f.lo
  have hh := f.large
  have h₁ := f.top hz (by omega)
  have h₂ := Nat.mul_le_mul_left p (show 6*d+1≤z from f.space hd hz hl ht)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at h₂
  have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨_,hc,_⟩ := f.part_pair hz.dvd (by omega)
  have hv := f.part (Nat.dvd_mul_left A p) (by omega)
  have h₄ := f.before.dual_shrink (by omega) (by omega : p*d=3*((p*d-1)/3)+1) (by omega)
    hv.2.1 (f.third hd ht he) hc hv.2.2 (by omega) (by
      intro i hi he
      obtain ⟨r,hr,hr',he'⟩ := hz
      have h₅ : 2*p<r := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc];omega : 2*p*z<r*z)
      have h₆ := Nat.mul_le_mul_right z (show 2*p+1≤r from h₅)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₆
      have h₇ := Nat.le_of_mul_le_mul_left
        (by rw [Nat.mul_left_comm p 2];rwa [Nat.mul_left_comm i] at he : p*(i*d)≤p*(2*z))
        (by omega : 0<p)
      have h₈ := Nat.mul_le_mul_left i (show 10000≤d by omega)
      rw [Nat.mul_comm i 10000] at h₈
      omega)
  exact h₄


structure SingleOmni (n b p A t : Nat) extends SingleInter n b p A t where
  once : ∀ d y, Removed p A d → Removed p A y → d<y → (p*d)%3=1 ∨ (p*y)%3=1

end A211384Rounding
#print axioms A211384Rounding.SpreadTrial.omni_far
#print axioms A211384Rounding.SingleInter.extra
#print axioms A211384Rounding.SingleInter.close
#print axioms A211384Rounding.SingleInter.end_range
