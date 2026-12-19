import A211384Track22FourBoundOneDual

/-!
# Divisibility pays for rounding the straddling multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleDual.extra (f : SingleDual n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (hp : 50≤p) (ht : t≤d) (hi : 0<i) (hl : i*(p*d)≤2*(p*z)) :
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
  have h₁₃ : 50*q≤p*d := by
    exact Nat.mul_le_mul hp h₇
  have ha := Nat.mul_le_mul_left i h₁₃
  rw [Nat.mul_left_comm i 50,Nat.mul_comm i q] at ha
  have hm := Nat.le_mul_of_pos_right q hi
  have h₁₀ : q*(6*(i+2)+1)≤q*(p*y-6*(p*z)) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q 6,Nat.mul_add,Nat.mul_comm q 2]
    omega
  have := Nat.le_of_mul_le_mul_left h₁₀ (by omega)
  omega

theorem SingleDual.close (f : SingleDual n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (hp : 50≤p) (ht : t≤d)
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

theorem SingleBaseTwo.end_pair (f : SingleBaseTwo n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hl : d<z)
    (ht : t≤d) (he : (p*d)%3=1) :
    halfQ (p*d)^2≤b^5*halfQ A := by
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
  apply Nat.le_trans h₄
  rw [Nat.pow_succ b 4,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (f.before.fo_compress (by omega : 1<3*A/5) (by decide : 0<2)
    (by decide : 0<1) (.inr (by decide)) (by omega : (A+1)/2≤1*(3*A/5)) (by omega)
    (by omega : A≤2*((A+1)/2)) hv.2.1 hv.2.2)

end A211384Rounding
#print axioms A211384Rounding.SingleDual.extra
#print axioms A211384Rounding.SingleDual.close
#print axioms A211384Rounding.SingleBaseTwo.end_pair
