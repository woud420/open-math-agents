import A211384Aligned20Localized

/-!
# Divisors of the smaller cofactor suffice to force the split
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

/-- Only prime pairs in l are considered here. Each base is a multiple of t. -/
def Internal (l t : ℕ) : Prop :=
  ∃ r s z, Nat.Prime r ∧ Nat.Prime s ∧ r∣l ∧ s∣l ∧ t∣z ∧
    (r*s*z ∣ l*l*t ∨ r*s*z ∣ l*(l+1)*t) ∧ mult r (s*z)< mult r z

private theorem internal_mono (he : ¬Internal l t) (_ht : 0<t)
    (hr : 0<r) (hs : 0<s) (hz : 0<z)
    (hd : r∣l) (hf : s∣l) (hg : t∣z)
    (hh : r*s*z ∣ l*l*t ∨ r*s*z ∣ l*(l+1)*t) :
    mult r z ≤ mult r (s*z) := by
  by_contra! h'
  obtain ⟨i,j,u,v,hi,hj,hu,hv,h₀⟩ := find_cross hr hs hz h'
  have hd₀ : i*j*(z*u*v)∣r*s*z := by
    rw [show i*j*(z*u*v)=(i*u)*(j*v)*z by ring]
    exact Nat.mul_dvd_mul_right (mul_dvd_mul hu hv) _
  exact he ⟨i,j,z*u*v,hi,hj,(dvd_mul_right i u).trans (hu.trans hd),
    (dvd_mul_right j v).trans (hv.trans hf),
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _,
    hh.imp (hd₀.trans ·) (hd₀.trans ·),h₀⟩

theorem internal_row (h : Aligned n p q l V) (he : ¬Internal l (q-p))
    (hr : r*s=l) :
    mult r (q-p) = mult r (p-1) ∧ mult r (p-1) = mult r (q-1) ∧
    mult r (q-p)*mult s (q-p)=V ∧ mult l (q-p)=V := by
  have ht := Nat.sub_pos_of_lt h.order
  have hq : 0<q-1 := by have := h.order;have := h.odd;omega
  have hr₀ := Nat.pos_of_mul_pos_right (show 0<r*s by rw [hr];exact h.size)
  have hs₀ := Nat.pos_of_mul_pos_left (show 0<r*s by rw [hr];exact h.size)
  have hd : r∣l := ⟨s,hr.symm⟩
  have hf : s∣l := ⟨r,hr.symm.trans (mul_comm ..)⟩
  have h₀ := internal_mono he ht hr₀ hs₀ ht hd hf dvd_rfl
    (.inl (by rw [hr];exact Nat.mul_dvd_mul_right (dvd_mul_right ..) _))
  have h₁ := internal_mono he ht hr₀ hr₀ (Nat.mul_pos hs₀ ht) hd hd (dvd_mul_left ..)
    (.inl (by rw [←mul_assoc, mul_assoc r r s,hr];exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hd _) _))
  have h₂ := h.monotone (Nat.le_of_dvd h.size hd) (i:=p-1) (j:=q-1)
    le_rfl (by have := h.order;omega) (by omega)
  rw [←mul_assoc,hr,←h.cofactor.1] at h₁
  have h₃ := internal_mono he ht hs₀ hr₀ hq hf hd
    (by rw [h.cofactor.2.1];exact dvd_mul_left ..)
    (.inr (by rw [h.cofactor.2.1,mul_comm s,hr,mul_assoc]))
  have h₆ := internal_mono he ht hs₀ hs₀ (Nat.mul_pos hr₀ ht) hf hf (dvd_mul_left ..)
    (.inl (by rw [←mul_assoc,mul_assoc s s r,mul_comm s r,hr];exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hf _) _))
  rw [←mul_assoc,mul_comm s r,hr,←h.cofactor.1] at h₆
  have h₇ := h.monotone (Nat.le_of_dvd h.size hf) (i:=p-1) (j:=q-1)
    le_rfl (by have := h.order;omega) (by omega)
  have h₈ := h.quotients.2.2.2.1
  have fac (x : ℕ) (hx : 0<x) : mult l x=mult s (r*x)*mult r x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,←hr,mul_comm r s,mul_assoc]
  rw [fac _ hq] at h₈
  obtain ⟨B,f,_⟩ := h.grid
  have h₉ := Nat.le_mul_of_pos_right V f.factor
  rw [←f.left,fac _ ht] at h₉
  have h₁₀ := h₀.trans (h₁.trans h₂)
  have h₁₁ := h₆.trans (h₇.trans h₃)
  have h₁₃ := Nat.mul_le_mul_left (mult s (r*(q-p))) h₁₀
  have h₁₄ := Nat.mul_le_mul_right (mult r (q-1)) h₁₁
  have h₁₅ := Nat.le_of_mul_le_mul_left (h₁₄.trans (h₈.le.trans h₉))
    (hs₀.trans_le (mult_lower (Nat.mul_pos hr₀ ht) _))
  have h₁₈ : mult l (q-p)=V := by
    rw [fac _ ht]
    exact le_antisymm (h₁₃.trans (h₁₄.trans h₈.le)) h₉
  refine ⟨by omega,by omega,?_,h₁₈⟩
  rw [←h₁₈]
  apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
  rw [←mult_eq,mul_assoc,←mult_eq,show mult r (q-p)=mult r (s*(q-p)) by omega,←mult_eq,←hr,mul_assoc]

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.internal_row
