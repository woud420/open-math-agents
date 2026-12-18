import A211384Aligned20Cross

/-!
# The entire rectangle has exact multiplicative quotients when no local strict drop occurs
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem cross_mono (he : ¬Cross l k t) (ht : 0<t) (hl : 0<l) (hk : 0<k)
    (hr : r*x∣l) (hs : s*y∣k) : mult r (t*x*y) ≤ mult r (s*(t*x*y)) := by
  by_contra! hh
  have hx := Nat.pos_of_dvd_of_pos hr hl
  have hy := Nat.pos_of_dvd_of_pos hs hk
  obtain ⟨i,j,u,v,hi,hj,hu,hv,h₀⟩ := find_cross (Nat.pos_of_mul_pos_right hx)
    (Nat.pos_of_mul_pos_right hy) (Nat.mul_pos (Nat.mul_pos ht (Nat.pos_of_mul_pos_left hx))
      (Nat.pos_of_mul_pos_left hy)) hh
  apply he
  refine ⟨i,j,u*x,v*y,hi,hj,?_,?_,?_⟩
  · rw [←mul_assoc];exact (Nat.mul_dvd_mul_right hu _).trans hr
  · rw [←mul_assoc];exact (Nat.mul_dvd_mul_right hv _).trans hs
  rw [show t*(u*x)*(v*y)=t*x*y*u*v by ring];exact h₀

theorem rectangle (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hr : r∣l) (hs : s∣l+1) : mult r (s*(q-p))=mult r (q-p) := by
  have ht := Nat.sub_pos_of_lt h.order
  have hk : 0<l+1 := by omega
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have h₀ : mult r (q-p) ≤ mult r (s*(q-p)) := by
    simpa using cross_mono he ht h.size hk (r:=r) (s:=s) (x:=1) (y:=1) (by simpa) (by simpa)
  have h₁ : mult r (s*(q-p)) ≤ mult r ((l+1)*(q-p)) := by
    obtain ⟨j,hj⟩ := hs
    have hz := cross_mono he ht h.size hk (r:=r) (s:=j) (x:=1) (y:=s)
      (by simpa) (by rw [mul_comm,hj])
    rw [mul_one,mul_comm (q-p),←mul_assoc,mul_comm j,←hj] at hz
    exact hz
  obtain ⟨i,hi⟩ := hr
  have hi₀ := Nat.pos_of_mul_pos_left (show 0<r*i by rw [←hi];exact h.size)
  have h₂ := cross_mono he ht h.size hk (r:=i) (s:=l+1) (x:=r) (y:=1)
    (by rw [mul_comm,←hi]) (by simp)
  rw [mul_one,mul_comm (q-p)] at h₂
  have fac (x : ℕ) (hx : 0<x) : mult l x=mult i (r*x)*mult r x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,hi,mul_comm r i,mul_assoc]
  have hz := h.quotients.2.2.2.1.trans (h.cross_split he).2.1.symm
  rw [h.cofactor.2.1,fac _ (Nat.mul_pos hk ht),fac _ ht,mul_left_comm r] at hz
  have h₃ := Nat.mul_le_mul_right (mult r (q-p)) h₂
  rw [←hz] at h₃
  exact le_antisymm (h₁.trans (Nat.le_of_mul_le_mul_left h₃ (hi₀.trans_le
    (mult_lower (Nat.mul_pos hk (Nat.mul_pos hr₀ ht)) _)))) h₀

theorem rectangle_full (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hr : r*x∣l) (hs : s*y∣l+1) :
    mult r (s*((q-p)*x*y)) = mult r ((q-p)*x*y) := by
  have ht := Nat.sub_pos_of_lt h.order
  have hk : 0<l+1 := by omega
  have hx := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hr h.size)
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hs hk)
  have hx' := (dvd_mul_left x r).trans hr
  have hy' := (dvd_mul_left y s).trans hs
  have fac {j : ℕ} (hj : 0<j) :
      mult (r*x) j=mult r (x*j)*mult x j := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hj)
    rw [←mult_eq,mul_assoc r,mul_assoc,←mult_eq,←mult_eq]
  have hz := (h.rectangle he hr hs).trans (h.rectangle he hr hy').symm
  rw [fac (Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hk) ht),fac (Nat.mul_pos hy ht),
    h.rectangle he hx' hs,h.rectangle he hx' hy'] at hz
  rw [show s*((q-p)*x*y)=x*(s*y*(q-p)) by ring,show (q-p)*x*y=x*(y*(q-p)) by ring]
  exact Nat.eq_of_mul_eq_mul_right (hx.trans_le (mult_lower ht _)) hz

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.rectangle
#print axioms A211384Reflect19.Aligned.rectangle_full
