import A211384Track22FiniteSpanDoubleSix
import A211384Track22OriginCube

/-!
# Effective thresholds at binary peaks with a large slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SpanSixOdd.minimum (h : SpanSixOdd z) (hz : 0<z) : 255255≤z := by
  obtain ⟨p,r,s,t,w,v,fp,fr,fs,ft,fw,fv,hl,hr,hs,ht,hw,hv⟩ := h
  have hd := ((fp.coprime fr (by omega)).mul_right ((fp.coprime fs (by omega)).mul_right
    ((fp.coprime ft (by omega)).mul_right ((fp.coprime fw (by omega)).mul_right
      (fp.coprime fv (by omega)))))).mul_dvd_of_dvd_of_dvd fp.dvd
        (fr.corner_five fs ft fw fv hs ht hw hv)
  have h₁ := lane_small_prime fr.prime (by omega)
  have h₂ := lane_small_prime fs.prime (by omega)
  have h₃ := lane_small_prime ft.prime (by omega)
  have h₄ := lane_small_prime fw.prime (by omega)
  have h₅ := lane_small_prime fv.prime (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : 3≤p) (Nat.mul_le_mul (by omega : 5≤r)
    (Nat.mul_le_mul (by omega : 7≤s) (Nat.mul_le_mul (by omega : 11≤t)
      (Nat.mul_le_mul (by omega : 13≤w) (by omega : 17≤v)))))) (Nat.le_of_dvd hz hd)

theorem FiveOdd.even_minimum (h : FiveOdd z) (hz : 0<z) (he : 2∣z) : 30030≤z := by
  obtain ⟨x,rfl⟩ := he
  obtain ⟨p,r,s,t,w,fp,fr,fs,ft,fw,hl,hr,hs,ht,hw⟩ := h.ordered
  have hc : FiveOdd x :=
    ⟨p,r,s,t,w,fp.odd_half hl,fr.odd_half (by omega),fs.odd_half (by omega),
      ft.odd_half (by omega),fw.odd_half (by omega),hl,hr,hs,ht,
      by omega,by omega,by omega,by omega,by omega⟩
  have := hc.minimum (by omega)
  omega

theorem Peak.slot_minimum (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) :
    30030≤z ∧ (¬2∣z → 255255≤z) ∧ (¬FiveOdd z → 83160≤z ∧ OddWindow z) := by
  have ho := h.odd_window hz hs hf hh
  have ht := fun he => (h.span_double_six hz he hs hf hh).minimum (by omega)
  refine ⟨?_,ht,fun he => ho.resolve_left he⟩
  by_cases he : 2∣z
  · rcases ho with h₁|h₁
    · exact h₁.even_minimum (by omega) he
    exact Nat.le_trans (by decide) h₁.1
  exact Nat.le_trans (by decide) (ht he)

end A211384Rounding
#print axioms A211384Rounding.SpanSixOdd.minimum
#print axioms A211384Rounding.FiveOdd.even_minimum
#print axioms A211384Rounding.Peak.slot_minimum
