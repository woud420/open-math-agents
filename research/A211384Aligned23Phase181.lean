import A211384Aligned23Block

/-!
# A block obstruction at cofactor 181
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

theorem gap_181 (h : Aligned n p q 180 V) (he : V=a 180) :
    2192572785284366707869147445824478180438811030780345070000∣a q-a p := by
  have ha : V=846720 := by
    rw [he,←table_eq 180 (by decide) (by decide)]
    decide +kernel
  apply h.double_gap
  rw [ha,show (180+1)*180*2=65160 by decide,←table_eq 65160 (by decide) (by decide)]
  decide +kernel

theorem exponent_181 (h : Aligned n p q 180 V) (he : V=a 180)
    (hv' : (V+1).Prime) (hr : r.Prime) (hs : a n=r^k) : 13757436720720∣k-1 := by
  have ha : V=846720 := by
    rw [he,←table_eq 180 (by decide) (by decide)]
    decide +kernel
  obtain ⟨j,d,hj,_,hv,hp,hk,_,hd⟩ := h.power_index hr hs
  have hj' : j=1 := by
    have hf := ((Nat.dvd_prime hv').mp (show r∣V+1 by
      rw [hv];exact dvd_pow_self _ hj.ne')).resolve_left hr.ne_one
    exact (Nat.pow_right_inj hr.one_lt).mp (hv.symm.trans (hf.symm.trans (pow_one r).symm))
  rw [hj',one_mul] at hk
  rw [hk,Nat.add_sub_cancel]
  have heq : 846721^d ≡ 1 [MOD 2192572785284366707869147445824478180438811030780345070000] := by
    have hh := (h.gap_181 he).trans (dvd_mul_left (a q-a p) V)
    rw [h.width.1] at hh
    rw [show 846721=V+1 by omega,←hp,OMA.A211384.prime_increment _ h.odd h.left]
    exact ((Nat.modEq_iff_dvd' (by omega : 1≤a (p-1)+1)).mpr
      (by rw [Nat.add_sub_cancel];exact hh)).symm
  have h₀ := hd 720 (by rw [ha];decide) ((by decide : 720∣2192572785284366707869147445824478180438811030780345070000).trans (h.gap_181 he))
  have hx0 := period (by decide : 0<321)
    (heq.of_dvd (by decide : 643∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx1 := period (by decide : 0<61)
    (heq.of_dvd (by decide : 367∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx2 := period (by decide : 0<95)
    (heq.of_dvd (by decide : 191∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx3 := period (by decide : 0<112)
    (heq.of_dvd (by decide : 113∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx4 := period (by decide : 0<27)
    (heq.of_dvd (by decide : 109∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx5 := period (by decide : 0<11)
    (heq.of_dvd (by decide : 89∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx6 := period (by decide : 0<29)
    (heq.of_dvd (by decide : 59∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  have hx7 := period (by decide : 0<23)
    (heq.of_dvd (by decide : 47∣2192572785284366707869147445824478180438811030780345070000)) (by decide +kernel) (by decide +kernel)
  exact Nat.lcm_dvd hx0 (Nat.lcm_dvd hx1 (Nat.lcm_dvd hx2 (Nat.lcm_dvd hx3 (Nat.lcm_dvd hx4 (Nat.lcm_dvd hx5 (Nat.lcm_dvd hx6 (Nat.lcm_dvd hx7 (h₀))))))))

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.gap_181
#print axioms A211384Reflect19.Aligned.exponent_181
