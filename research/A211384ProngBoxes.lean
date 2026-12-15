import A211384ProngAlign

/-!
# A scaled prime crossing must contain the drop

Suppose k is divisible by 4 and t>p prime with
p(p−1)≤kt<(k+1)(t−1)<p². If the two doubled indices have the same
quotient d at the half scale, then a(kt/2)=w a(t), with 3∣w and
d∣a(t−1). This gives incompatible residues in the short exact case.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem box_residue {p t k r l d : ℕ} (hp : 3≤p) (ht : t.Prime)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hs : a (p^2)≤a t^2) (hpt : p<t)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1))
    (hr : (k+1)*(t-1)<p^2)
    (hk : k=2*r) (he : 2∣r) (hℓ : (k+1)*(t-1)=2*l)
    (hd : mult 2 (r*t)=d) (hd' : mult 2 l=d) :
    ∃ w q, 0<w ∧ 3∣w ∧ a (r*t)=a t*w ∧ a (r*t)=d*(w*q)+w := by
  obtain ⟨u,h,h'⟩ := consecutive ht hp hw hs hpt hl hm hr
  have h₀ : 0<r*t := by
    have hh := (Nat.mul_pos (by omega : 0<p) (by omega : 0<p-1)).trans_le hl
    rw [hk,mul_assoc] at hh
    omega
  have h₁ := OMA.A211384.prime_increment t (by omega) ht
  obtain ⟨w,h₂⟩ := term_dvd (dvd_mul_left t r)
  have h₃ : 0<w := Nat.pos_of_mul_pos_left (show 0<a t*w by rw [←h₂];exact pos _ h₀)
  have h₄ : 3∣a (r*t) := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_of_dvd_left he t))
  rw [h₂] at h₄
  have h₅ : ¬3∣a t := by
    have h₆ : 2∣t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega);omega
    have h₇ := (by decide : 3∣a 2).trans (term_dvd h₆)
    omega
  have h₆ : u=d*w := by
    rw [hk,mul_assoc,mult_eq 2,hd,h₂,mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (pos _ ht.pos) h.symm
  have h₇ : d∣a (t-1) := by
    rw [hℓ,mult_eq 2,hd',h₆,mul_add,mul_one] at h'
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right d w) _)).mp
      (by rw [←h'];exact dvd_mul_right ..)
  obtain ⟨q,hq⟩ := h₇
  refine ⟨w,q,h₃,(Nat.prime_three.dvd_mul.mp h₄).resolve_left h₅,h₂,?_⟩
  rw [h₂,h₁,hq];ring

theorem short_box {g w q z : ℕ} (hg : 3∣g) (hw : 3∣w) (hw₀ : 0<w)
    (hw' : w≤g)
    (h : (z=(g+3)*(w*q)+w ∧ g*(g*(g+3)+1)<z ∧ z≤g*(g*(g+3)+1)+g) ∨
         (z=(g+2)*(w*q)+w ∧ z<g*((g+2)^2-1) ∧ g*((g+2)^2-1)≤z+g)) :
    False := by
  have h₀ := dvd_mul_of_dvd_left hw q
  rcases h with ⟨hz,hl,hr⟩|⟨hz,hl,hr⟩
  · have h₁ : g*(g*(g+3)+1)=(g+3)*(g*g)+g := by ring
    have h₂ : g*g<w*q := by
      by_contra! h
      have := Nat.mul_le_mul_left (g+3) h
      omega
    have h₃ := dvd_mul_of_dvd_left hg g
    have h₄ := Nat.mul_le_mul_left (g+3) (show g*g+3≤w*q by omega)
    rw [mul_add] at h₄
    omega
  have h₁ : g*((g+2)^2-1)+g=(g+2)*(g*(g+2)) := by
    rw [show (g+2)^2=g^2+4*g+3+1 by ring,Nat.add_sub_cancel];ring
  have h₂ : w*q<g*(g+2) := by
    by_contra! h
    have := Nat.mul_le_mul_left (g+2) h
    omega
  have h₃ := dvd_mul_of_dvd_left hg (g+2)
  have h₄ := Nat.mul_le_mul_left (g+2) (show w*q+3≤g*(g+2) by omega)
  rw [mul_add] at h₄
  omega

#print axioms box_residue
#print axioms short_box
end A211384Prong
