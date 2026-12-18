import A211384Aligned23Phase181
import A211384Aligned23Phase193

/-!
# The first two remaining aligned cases force enormous gaps and exponents
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

private theorem range268 (hk : k.Prime) (hl : 181≤k) (hu : k≤268) (he : k≠257) (ha : (a k).Prime) :
    k=181 ∨ k=193 := by
  have cert : ∀ i : Fin 269, i.val.Prime → 181≤ i.val → i.val≠257 →
      i.val=181 ∨ i.val=193 ∨ i.val=191 ∨ i.val=197 ∨ i.val=199 ∨ i.val=211 ∨ i.val=223 ∨ i.val=227 ∨ i.val=229 ∨ i.val=233 ∨ i.val=239 ∨ i.val=241 ∨ i.val=251 ∨ i.val=263 :=
    by decide +kernel
  rw [←table_eq k hk.pos (by omega)] at ha
  have hh : k=181 ∨ k=193 ∨ k=191 ∨ k=197 ∨ k=199 ∨ k=211 ∨ k=223 ∨ k=227 ∨ k=229 ∨ k=233 ∨ k=239 ∨ k=241 ∨ k=251 ∨ k=263 := cert ⟨k,by omega⟩ hk hl he
  rcases hh with e|e|hh
  · exact .inl e
  · exact .inr e
  exfalso
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show table5 191=914761 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 47∣914761) (by decide) (by decide) ha
  · rw [show table5 197=1146601 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 271∣1146601) (by decide) (by decide) ha
  · rw [show table5 199=1441441 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 53∣1441441) (by decide) (by decide) ha
  · rw [show table5 211=1965601 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 11∣1965601) (by decide) (by decide) ha
  · rw [show table5 223=2510821 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 61∣2510821) (by decide) (by decide) ha
  · rw [show table5 227=2695729 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 31∣2695729) (by decide) (by decide) ha
  · rw [show table5 229=2787841 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 7∣2787841) (by decide) (by decide) ha
  · rw [show table5 233=2884609 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 7∣2884609) (by decide) (by decide) ha
  · rw [show table5 239=3348073 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 59∣3348073) (by decide) (by decide) ha
  · rw [show table5 241=3810241 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 19∣3810241) (by decide) (by decide) ha
  · rw [show table5 251=4338265 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 5∣4338265) (by decide) (by decide) ha
  · rw [show table5 263=6988327 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 41∣6988327) (by decide) (by decide) ha

theorem prime_options (h : Aligned n p q l V) (hv : (V+1).Prime) :
    (269≤l+1 ∧ 8156017≤V+1) ∨
    ((l=180 ∨ l=192) ∧ 10^57≤a q-a p ∧ ∀ r k : ℕ, r.Prime → a n=r^k →
      118577659200<k) := by
  obtain ⟨hk,_,he,hu,_⟩ := h.prime_upper hv
  by_cases hh : 269≤l+1
  · have ha : a 269=8156017 := by
      rw [←table_eq 269 (by decide) (by decide)]
      decide +kernel
    exact .inl ⟨hh,by rw [hu,←ha];exact increasing.monotone hh⟩
  right
  obtain ⟨hl,_,hz⟩ := h.prime_range hv
  have hq := Nat.sub_pos_of_lt (increasing h.order)
  rcases range268 hk hl (by omega) hz (hu ▸ hv) with h₁|h₁
  · obtain rfl : l=180 := by omega
    refine ⟨.inl rfl,(by decide : 10^57≤2192572785284366707869147445824478180438811030780345070000).trans
      (Nat.le_of_dvd hq (h.gap_181 he)),?_⟩
    intro r k hr hs
    have := (h.upper_exponent hr hs).1
    have := Nat.le_of_dvd (by omega : 0<k-1) (h.exponent_181 he hv hr hs)
    omega
  obtain rfl : l=192 := by omega
  refine ⟨.inr rfl,(by decide : 10^57≤1293423792378937411784180900192256022313067345585393093387429384000).trans
    (Nat.le_of_dvd hq (h.gap_193 he)),?_⟩
  intro r k hr hs
  have := (h.upper_exponent hr hs).1
  have := Nat.le_of_dvd (by omega : 0<k-1) (h.exponent_193 he hv hr hs)
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_options
