import A211384Track22FiniteOrbitSourceWidth

/-!
# A count depending only on small divisors of the peak base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_source_many (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hn : z≤2^n) (hb : Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : d∣z) (hl : 24*i*d≤2*q)
    (hc : 2≤d.primeFactors.card) (ht : t<d.primeFactors.card) :
    OriginWide q z b t := by
  have hd' := Nat.pos_of_dvd_of_pos hd (by omega : 0<z)
  apply h.orbit_source_width hz hs hf hh hi hp hq hw
    (Nat.div_pos (Nat.le_of_dvd (by omega : 0<z) hd) hd') hn hb d.primeFactors _
    (fun r hr s hs' he=>(Nat.coprime_primes (Nat.mem_primeFactors.mp hr).1
      (Nat.mem_primeFactors.mp hs').1).mpr he) ht
  intro r hr
  obtain ⟨hr',hr₀,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨v,hv⟩ := hr₀
  have hv' : 1<v := by
    have hh' := Nat.pos_of_mul_pos_left (show 0<r*v by omega)
    by_contra! hu
    rw [hv,show v=1 by omega,Nat.mul_one,Nat.Prime.primeFactors hr',
      Finset.card_singleton] at hc
    omega
  refine ⟨hr'.one_lt,v,hv',?_,?_⟩
  · rw [hv,Nat.mul_left_comm (24*i) r] at hl
    have h₀ := Nat.mul_le_mul_right (24*i*v) hr'.one_lt
    omega
  rw [←Nat.mul_assoc v r,Nat.mul_comm v r,←hv,Nat.mul_div_cancel' hd]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_source_many
