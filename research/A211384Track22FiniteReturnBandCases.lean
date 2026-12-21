import A211384Track22FiniteReturnBandPower

/-!
# Applying a concentrated cluster or the ordinary cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_band_compact (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) (he : s*x=z) (hr : s=z.minFac)
    (ho : ¬2∣z) (hi : i=Nat.log 2 s) (hj : j=Nat.log 2 z)
    (hm : m=(x.primeFactors.erase s).card) (ha : 2^i<s)
    (hv : v≤2) (hb : 0<b) (hw : ReturnBand i j m v b) :
    Q 2 d*Q z q≤a q := by
  let S := z.primeFactors
  have hp (r : Nat) (h : r∈S) : 2^i≤r ∧ 1<r ∧ ¬2∣r ∧ r∣z := by
    obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp h
    have := Nat.minFac_le_of_dvd ht.two_le hd
    exact ⟨by omega,ht.one_lt,fun hv=>ho (Nat.dvd_trans hv hd),hd⟩
  have hh : (∏ r∈S,r)≤z := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd z)
  have hh' : m+1=S.card := by rw [hm];exact return_octave_card (by omega) (by omega) he hr
  obtain ⟨w,hu,hu'⟩ := return_band_get hp hh hh' hv (by rwa [←hj] : ReturnBand i (Nat.log 2 z) m v b)
  obtain ⟨_,hg,k,hk,hy⟩ := hw
  have hx := return_band_dyad ha hj (by omega : (j-2*(i+v))+(i+1+2*v)+i=j+1)
  have hz' : 2^(j-2*(i+v))*w^2≤z := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' 2)) ?_
    rw [←Nat.pow_mul,Nat.mul_comm (i+v),←Nat.pow_add,Nat.sub_add_cancel hg,hj]
    exact Nat.pow_log_le_self _ (by omega)
  have hu₀ := h.return_band_cost hz hc hs hf (return_band_hq h.base hq) he hr ho hx hu hz'
  rw [←hm,←hi] at hu₀
  refine h.return_octave_gradient hz hd hl hb hu₀ (k:=m+k)
    (by rw [Nat.add_mul m];exact Nat.add_le_add le_rfl hk) ?_
  exact return_band_power (by omega) hq (by rw [←hj];omega)

theorem Peak.return_band_plain (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) (he : s*x=z) (hr : s=z.minFac)
    (ho : ¬2∣z) (hi : i=Nat.log 2 s) (hj : j=Nat.log 2 z)
    (hm : m=(x.primeFactors.erase s).card) (ha : 2^i<s) (ht : i*m+i≤j)
    (hw : ReturnPlain i j m) :
    Q 2 d*Q z q≤a q := by
  have hx := return_band_dyad ha hj (by omega : 0+(j+1-i)+i=j+1)
  rw [Nat.add_zero] at hx
  have hy := h.return_log_mix_cost hz hc hs hf (return_band_hq h.base hq) he hr ho
    (Nat.le_trans (Nat.sub_le ..) hx)
  rw [←hm,←hi] at hy
  refine h.return_octave_gradient hz hd hl (by decide : 0<1)
    (j:=m) (k:=m) (t:=i*m+(j+1-i)) (by simpa using hy) (by omega) ?_
  exact return_band_power (by omega) hq (by rw [←hj];unfold ReturnPlain at hw;omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_band_compact
#print axioms A211384Rounding.Peak.return_band_plain
