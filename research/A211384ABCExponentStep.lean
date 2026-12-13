import A211384ABCMaxDivisor

/-!
# An exponent obstruction for intermediate divisors

For e = d / minFac(d), the power at e controls the largest possible
rounding gap at d. If d does not itself give a unit step, this rules
out every m with a(n) ≤ a(d)^m and a(e)^m ≤ a(d).
-/

namespace A211384Bridge.Descent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

theorem gap_growth {n d r t k U : ℕ} (hd : 2<d) (hdv : d∣n) (hd' : d-1∣n-1)
    (hu : a n = a (n-1)+1) (hr : r.Prime) (had : a d=r^t)
    (hnu : a d ≠ a (d-1)+1) (hk : 0<k) (hU : 2*U ≤ a d)
    (he : U*a n = (a d)^k) : a d < (a (d / d.minFac))^k := by
  have hgp := gap_pos (d:=d) (by omega)
  have hg := gap_add (d:=d) (by omega)
  have hlo := jump_lower (by omega : 1<d) hdv hd' hu hk hU he hnu
  have hhi := gap_lt_max hd hdv hd' hu hr had hnu
  have hp : 0<a d := pos d (by omega)
  have hu₀ : 0<U := by
    have := pow_pos hp k
    by_contra! h
    rw [show U=0 by omega,zero_mul] at he
    omega
  have hk₂ : 2 ≤ k := by
    by_contra! h
    rw [show k=1 by omega,pow_one] at he
    have hh := term_dvd hdv
    have han : 0 < a n := by omega
    have hle := Nat.le_of_dvd han hh
    have hge : a n ≤ U*a n := Nat.le_mul_of_pos_left _ hu₀
    have hdn : d≤n := increasing.le_iff_le.mp hle
    have : d=n := le_antisymm hdn (increasing.le_iff_le.mp (by omega))
    subst d
    exact hnu hu
  have h : gap d ^ k + gap d ≤ a (d / d.minFac) ^ k := by
    have hm := Nat.pow_le_pow_left hhi.le (k-1)
    have hp' := Nat.le_self_pow (by omega : k-1≠0) (gap d)
    have hmul := Nat.mul_le_mul hm (show gap d+1≤a (d / d.minFac) by omega)
    rw [mul_add,mul_one,←pow_succ,←pow_succ,Nat.sub_add_cancel hk] at hmul
    omega
  omega

theorem descend {n d r s m : ℕ} (hd : 2<d) (hdv : d∣n) (hd' : d-1∣n-1)
    (hu : a n = a (n-1)+1) (hr : r.Prime) (ha : a n=r^s)
    (hupp : a n ≤ (a d)^m) (hlow : (a (d / d.minFac))^m ≤ a d) :
    a d = a (d-1)+1 ∧ ∃ k, 0<k ∧ k≤m ∧ a n=(a d)^k := by
  obtain ⟨t,k,ht,hts,had,hk,hl,hh,h⟩ := divisor_power (by omega : 1<d) hdv hd' hu hr ha
  rw [ha,had,←pow_mul] at hupp
  have hs := (Nat.pow_le_pow_iff_right hr.one_lt).mp hupp
  have hkm : k≤m := by
    rw [hk]
    apply (Nat.div_lt_iff_lt_mul ht).mpr
    rw [mul_comm]
    omega
  have hk₀ : 0<k := by rw [hk]; exact Nat.succ_pos _
  rcases h with h|h
  · exact ⟨h.1,k,hk₀,hkm,by rw [ha,had,←pow_mul,h.2]⟩
  · obtain ⟨_,_,_,he,hU⟩ := first_exponent hr ht hts
    rw [←hk,←ha,←had] at he
    rw [←hk,←had] at hU
    have hg := gap_growth hd hdv hd' hu hr had h.1 hk₀ hU he
    have hp := Nat.pos_of_mem_properDivisors (max_dvd (show 1<d by omega)).1
    exact ((hg.trans_le ((Nat.pow_le_pow_right (pos _ hp) hkm).trans hlow)).false).elim

theorem exponent_obstruction {n d r s t v : ℕ} (hd : 2<d)
    (hdv : d∣n) (hd' : d-1∣n-1) (hu : a n = a (n-1)+1)
    (hr : r.Prime) (ha : a n=r^s) (had : a d=r^t)
    (he : a (d / d.minFac)=r^v) (hnu : a d ≠ a (d-1)+1) :
    t < v*((s-1)/t+1) ∧ t^2 < v*(s+t) := by
  have hi : d≤a d := increasing.id_le d
  have ht : 0<t := by
    by_contra! h
    rw [show t=0 by omega,pow_zero] at had
    omega
  have hts : t≤s := by
    have h := Nat.le_of_dvd (show 0<a n by omega) (term_dvd hdv)
    rw [had,ha] at h
    exact (Nat.pow_le_pow_iff_right hr.one_lt).mp h
  let k := (s-1)/t+1
  obtain ⟨hk,hl,hh,h₁,h₂⟩ := first_exponent hr ht hts
  rw [←ha,←had] at h₁
  rw [←had] at h₂
  have hm := gap_growth hd hdv hd' hu hr had hnu hk h₂ h₁
  rw [had,he,←pow_mul] at hm
  have hlt : t<v*k := (pow_right_strictMono₀ hr.one_lt).lt_iff_lt.mp hm
  refine ⟨hlt,?_⟩
  calc
    _ = t*t := sq _
    _ < v*k*t := Nat.mul_lt_mul_of_pos_right hlt ht
    _ = v*(t*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left v hh.le

#print axioms descend
#print axioms exponent_obstruction
end A211384Bridge.Descent
