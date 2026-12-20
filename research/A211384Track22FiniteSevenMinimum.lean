import A211384Track22FiniteSevenPower

/-!
# Explicit thresholds in the seven-prime case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SevenFactors.minimum (h : SevenFactors d) (hd : 0<d) :
    510510≤d ∧ (¬2∣d → 4849845≤d) := by
  obtain ⟨p,r,s,t,u,v,w,fp,fr,fs,ft,fu,fv,fw,hr,hs,ht,hu,hv,hw⟩ := h
  have hh := ((fp.coprime fr (by omega)).mul_right ((fp.coprime fs (by omega)).mul_right
    ((fp.coprime ft (by omega)).mul_right ((fp.coprime fu (by omega)).mul_right
      ((fp.coprime fv (by omega)).mul_right (fp.coprime fw (by omega))))))).mul_dvd_of_dvd_of_dvd
        fp.dvd (fr.six_dvd fs ft fu fv fw hs ht hu hv hw)
  have hp := fp.prime.large
  have h₁ := lane_small_prime fs.prime (by omega)
  have h₂ := lane_small_prime ft.prime (by omega)
  have h₃ := lane_small_prime fu.prime (by omega)
  have h₄ := lane_small_prime fv.prime (by omega)
  have h₅ := lane_small_prime fw.prime (by omega)
  have hi := Nat.le_of_dvd hd hh
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul hp (Nat.mul_le_mul (by omega : 3≤r)
      (Nat.mul_le_mul (by omega : 5≤s) (Nat.mul_le_mul (by omega : 7≤t)
        (Nat.mul_le_mul (by omega : 11≤u) (Nat.mul_le_mul (by omega : 13≤v)
          (by omega : 17≤w))))))) hi
  intro ho
  have hn : p≠2 := fun he=>ho (he ▸ fp.dvd)
  have := lane_small_prime fr.prime (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : 3≤p) (Nat.mul_le_mul (by omega : 5≤r)
    (Nat.mul_le_mul (by omega : 7≤s) (Nat.mul_le_mul (by omega : 11≤t)
      (Nat.mul_le_mul (by omega : 13≤u) (Nat.mul_le_mul (by omega : 17≤v)
        (by omega : 19≤w))))))) hi

theorem Peak.seven_minimum (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : p=q ∨ 2*multiplier (p*q*z)≤z) :
    510510≤z ∧ (¬2∣z → 4849845≤z) := by
  rcases hm with rfl|hm
  · exact (h.equal_seven hz hs hf hh).minimum (by omega)
  exact (h.slot_seven hz hs hf hh hm).minimum (by omega)

end A211384Rounding
#print axioms A211384Rounding.SevenFactors.minimum
#print axioms A211384Rounding.Peak.seven_minimum
