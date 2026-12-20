import A211384Track22FiniteCornerRiseCore

/-!
# Injecting the essential rows into the surviving primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem RiseCore.private_power (h : RiseCore p q z m s l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : i∈l) :
    ∃ t, t∣s ∧ RiseMark p q l i t := by
  have hs : 0<riseRetained p q s i := Nat.gcd_pos_of_pos_left _ h.pos
  have ht := Nat.pos_of_dvd_of_pos (rise_net_dvd p q s (l.erase i)) h.pos
  have hn : ¬riseRetained p q s i∣riseNet p q s (l.erase i) := by
    intro hd
    have hv : riseNet p q s l∣riseNet p q s (l.erase i) := by
      apply Finset.lcm_dvd
      intro j hj
      by_cases he : j=i
      · rwa [he]
      exact Finset.dvd_lcm (Finset.mem_erase.mpr ⟨he,hj⟩)
    have hu := Nat.pos_of_dvd_of_pos (rise_floor_dvd hp hq hz
      (fun j hj=>(h.rows j hj).1)) (corner_num_pos hz)
    have hf : riseFloor p q z (l.erase i)∣riseFloor p q z l :=
      Finset.lcm_dvd fun j hj=>Finset.dvd_lcm (Finset.mem_erase.mp hj).2
    exact Nat.not_le_of_gt h.fails (le_trans (Nat.le_of_dvd ht hv) (le_trans
      (h.prior _ (Finset.erase_ssubset hi)) (Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hf))))
  obtain ⟨t,k,he,hk,hd,hx⟩ := corner_factor hs ht hn
  have hy := Nat.dvd_trans hd (Nat.gcd_dvd_left s (lossDiv p q i))
  refine ⟨t,Nat.dvd_trans (dvd_pow_self t (by omega : k≠0)) hy,he,k,hk,
    Nat.dvd_trans hd (Nat.gcd_dvd_right ..),?_⟩
  intro j hj hne hh
  have hw : t^k∣riseRetained p q s j := Nat.dvd_gcd hy hh
  exact hx (Nat.dvd_trans hw (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hj⟩)))

theorem RiseCore.distinct (h : RiseCore p q z m s l) (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    l.card≤s.primeFactors.card := by
  choose! f hf using fun i hi=>h.private_power hp hq hz (i:=i) hi
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp (hf i hi).2.1,(hf i hi).1,h.pos.ne'⟩
  intro i hi j hj he
  exact (hf i hi).2.separate (by rw [he];exact (hf j hj).2) hi hj

end A211384Rounding
#print axioms A211384Rounding.RiseCore.private_power
#print axioms A211384Rounding.RiseCore.distinct
