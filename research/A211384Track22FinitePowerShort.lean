import A211384Track22FinitePowerRepeat
import Mathlib.Tactic.Ring

/-!
# The jump at a cube with minimal growth

Suppose the square has value g X^m and jump g, where X=a(p).
Equality a(p³)=X a(p²) forces the cube jump to have the form
(g-y)X+y with 1 ≤ y ≤ g. No unit step is needed here.
-/

namespace A211384Rounding.PowerLoss

variable {p g m k X j y : ℕ}

theorem short_cross (hp : p.Prime) (hp₃ : 3 ≤ p) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hdg : g ∣ a p)
    (ha : a (p^k) = g * a p^m)
    (hb : a (p^k-1) = g * (a p^m-1))
    (he : a (p^(k+1)) = g * a p^(m+1)) :
    a (p*(p^k-1)) + g * a p = a (p^(k+1)) := by
  have hp₁ := prime_step (prime_iff.mpr hp) hp₃
  have hp₂ := hp.one_lt.trans (above hp.one_lt)
  have hp₄ : p < p^k := by simpa using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k)
  have hm₁ : a p < a p^m := by
    simpa using Nat.pow_lt_pow_right hp₂ (show 1 < m by omega)
  have hc₀ : (a p).Coprime (a (p-1)) := by
    rw [hp₁]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hc : (a (p^k)).Coprime (a (p-1)) := by
    rw [ha]
    exact (hc₀.of_dvd_left hdg).mul_left (hc₀.pow_left _)
  have hd := hc.mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right (p^k) (p-1))) (divides (Nat.dvd_mul_left (p-1) (p^k)))
  have h₀ : p < p*p^k := hp₄.trans_le (Nat.le_mul_of_pos_left _ hp.pos)
  have hi := strict_index (show p^k*(p-1) < p*(p^k-1) by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_comm (p^k) p]
    omega)
  have hj := strict_index (show p*(p^k-1) < p^(k+1) by
    rw [Nat.mul_sub,Nat.mul_one,pow_succ' p k]
    omega)
  have hl := lt_of_le_of_lt (Nat.le_of_dvd (positive
    (Nat.mul_pos (Nat.pow_pos hp.pos) (by omega : 0 < p-1))) hd) hi
  obtain ⟨v,hv⟩ := divides (Nat.dvd_mul_left (p^k-1) p)
  have hv₀ : a p ≤ v := by
    rw [ha,hv,hb,Nat.mul_assoc,Nat.mul_assoc] at hl
    have hl' := Nat.lt_of_mul_lt_mul_left hl
    by_contra! h
    have := Nat.mul_le_mul (Nat.sub_le (a p^m) 1) (show v ≤ a (p-1) by omega)
    omega
  have hv₁ : v ≤ a p := by
    rw [hv,hb,he,pow_succ _ m,Nat.mul_assoc] at hj
    have hj' := Nat.lt_of_mul_lt_mul_left hj
    by_contra! h
    have hh := Nat.mul_le_mul_left (a p^m-1) (show a p + 1 ≤ v by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul] at hh
    omega
  rw [hv,hb,he,show v=a p by omega,pow_succ _ m,Nat.mul_assoc,← Nat.mul_add]
  have h₁ := Nat.le_mul_of_pos_left (a p) (by omega : 0 < a p^m)
  rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel h₁]

theorem jump_digits (hx : 2 ≤ X) (hg' : g ≤ X-1)
    (hj : 1 ≤ j) (hu : j < g*X) (hd : j ≡ g [MOD X-1]) :
    ∃ y, 1 ≤ y ∧ y ≤ g ∧ j = (g-y)*X + y := by
  have h₁ : g ≤ j := by
    by_contra! hl
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hd)
    omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' h₁).mp hd.symm
  have hz' : z < g := by
    by_contra! h
    have := Nat.mul_le_mul_left (X-1) h
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm X g] at this
    omega
  refine ⟨g-z,by omega,by omega,?_⟩
  rw [show g-(g-z)=z by omega]
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm X z] at hz
  have := Nat.le_mul_of_pos_right z (by omega : 0 < X)
  omega

theorem short_jump (hp : p.Prime) (hp₃ : 3 ≤ p) (hm : 2 ≤ m)
    (hdg : g ∣ a p) (hg' : g < a p)
    (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1))
    (he : a (p^3) = g * a p^(m+1)) :
    ∃ y, 1 ≤ y ∧ y ≤ g ∧ a (p^3-1) + ((g-y)*a p+y) = g * a p^(m+1) := by
  have h₁ := short_cross hp hp₃ hm (by decide : 2 ≤ 2) hdg ha hb he
  rw [show 2+1=3 by decide] at h₁
  have h₂ := strict_index (show p*(p^2-1) < p^3-1 by
    have h₀ : p < p*p^2 := by nlinarith
    rw [Nat.mul_sub,Nat.mul_one,pow_succ' p 2]
    omega)
  have h₃ := strict_index (show p^3-1 < p^3 from Nat.sub_lt (Nat.pow_pos hp.pos) (by decide))
  let j := a (p^3) - a (p^3-1)
  have hj : a (p^3-1) + j = g * a p^(m+1) := by unfold j;omega
  have h₄ := prime_step (prime_iff.mpr hp) hp₃
  have h₅ : a p - 1 ∣ a (p^3-1) := by
    rw [h₄,Nat.add_sub_cancel]
    exact divides (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 3))
  have h₆ : a p - 1 ∣ a p^(m+1)-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one (a p) (Nat.one_dvd (m+1))
  have h₇ : g ≡ g * a p^(m+1) [MOD a p-1] := by
    have hl := Nat.le_mul_of_pos_right g (Nat.pow_pos (n:=m+1) (positive hp.pos))
    apply (Nat.modEq_iff_dvd' hl).mpr
    simpa only [Nat.mul_sub,Nat.mul_one] using (dvd_mul_of_dvd_right h₆ g)
  have h₈ : j ≡ g * a p^(m+1) [MOD a p-1] := by
    rw [← hj]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_left ..)).mpr (by rwa [Nat.add_sub_cancel])
  have hg := Nat.pos_of_dvd_of_pos hdg (positive hp.pos)
  obtain ⟨y,hy,hg₁,heq⟩ := jump_digits (by omega) (by omega)
    (show 1 ≤ j by omega) (by omega) (h₈.trans h₇.symm)
  exact ⟨y,hy,hg₁,by rwa [←heq]⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.short_jump
