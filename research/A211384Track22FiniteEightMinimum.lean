import A211384Track22FiniteEightPower

/-!
# New explicit lower bounds for high slots
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 800000 in
theorem EightFactors.minimum (h : EightFactors d) (hd : 0<d) :
    9699690≤d ∧ (¬2∣d → 111546435≤d) := by
  obtain ⟨p,r,s,t,u,v,w,y,fp,fr,fs,ft,fu,fv,fw,fy,hr,hs,ht,hu,hv,hw,hy⟩ := h
  have hh := ((fp.coprime fr (by omega)).mul_right ((fp.coprime fs (by omega)).mul_right
    ((fp.coprime ft (by omega)).mul_right ((fp.coprime fu (by omega)).mul_right
      ((fp.coprime fv (by omega)).mul_right ((fp.coprime fw (by omega)).mul_right
        (fp.coprime fy (by omega)))))))).mul_dvd_of_dvd_of_dvd
        fp.dvd (fr.seven_dvd fs ft fu fv fw fy hs ht hu hv hw hy)
  have hp := fp.prime.large
  have := lane_small_prime fs.prime (by omega)
  have := lane_small_prime ft.prime (by omega)
  have := lane_small_prime fu.prime (by omega)
  have := lane_small_prime fv.prime (by omega)
  have := lane_small_prime fw.prime (by omega)
  have := lane_small_prime fy.prime (by omega)
  have hi := Nat.le_of_dvd hd hh
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul hp (Nat.mul_le_mul (by omega : 3≤r)
      (Nat.mul_le_mul (by omega : 5≤s) (Nat.mul_le_mul (by omega : 7≤t)
        (Nat.mul_le_mul (by omega : 11≤u) (Nat.mul_le_mul (by omega : 13≤v)
          (Nat.mul_le_mul (by omega : 17≤w) (by omega : 19≤y)))))))) hi
  intro ho
  have hn : p≠2 := fun he=>ho (he ▸ fp.dvd)
  have := lane_small_prime fr.prime (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : 3≤p) (Nat.mul_le_mul (by omega : 5≤r)
    (Nat.mul_le_mul (by omega : 7≤s) (Nat.mul_le_mul (by omega : 11≤t)
      (Nat.mul_le_mul (by omega : 13≤u) (Nat.mul_le_mul (by omega : 17≤v)
        (Nat.mul_le_mul (by omega : 19≤w) (by omega : 23≤y)))))))) hi

theorem SevenCluster.minimum (h : SevenCluster d) : 37182145≤d := by
  obtain ⟨p,r,s,t,u,v,w,x,_,fr,fs,ft,fu,fv,fw,hr,hs,ht,hu,hv,hw,hx,hh,_,hp,_⟩ := h
  have := lane_small_prime fr (by omega)
  have := lane_small_prime fs (by omega)
  have := lane_small_prime ft (by omega)
  have := lane_small_prime fu (by omega)
  have := lane_small_prime fv (by omega)
  have := lane_small_prime fw (by omega)
  rw [hh]
  exact Nat.mul_le_mul hp (Nat.mul_le_mul (by omega : 7≤r)
    (Nat.mul_le_mul (by omega : 11≤s) (Nat.mul_le_mul (by omega : 13≤t)
      (Nat.mul_le_mul (by omega : 17≤u) (Nat.mul_le_mul (by omega : 19≤v)
        (Nat.mul_le_mul (by omega : 23≤w) hx))))))

theorem Peak.eight_minimum (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : p=q ∨ 2*multiplier (p*q*z)≤z) :
    9699690≤z ∧ (¬2∣z → 37182145≤z) := by
  rcases h.eight_or_cluster hz hs hf hh hm with hi|hi
  · obtain ⟨ha,hb⟩ := hi.minimum (by omega)
    exact ⟨ha,fun he=>Nat.le_trans (by decide) (hb he)⟩
  have := hi.minimum
  exact ⟨by omega,fun _=>by omega⟩

end A211384Rounding
#print axioms A211384Rounding.EightFactors.minimum
#print axioms A211384Rounding.SevenCluster.minimum
#print axioms A211384Rounding.Peak.eight_minimum
