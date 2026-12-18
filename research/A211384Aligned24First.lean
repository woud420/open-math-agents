import A211384Aligned24Path

/-!
# Actual descent at both of the first surviving prime cofactors
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem descend_181 (h : Aligned n p q 180 V) (he : V=a 180) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (180+1)*(p-1)
  change a u+a 180=a (u+180) at hu
  change 65160∣u at hb
  have h0 : 192∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h1 : 198∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h2 : 210∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h3 : 216∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have hd : 120415680∣u := Nat.lcm_dvd h0 (Nat.lcm_dvd h1 (Nat.lcm_dvd h2 (Nat.lcm_dvd h3 (hb))))
  have hc : Checks 120415680 180 [154,140,135,126,108,96,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  have := h.bad.1
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt this) (by decide))) hd hu


theorem descend_193 (h : Aligned n p q 192 V) (he : V=a 192) : Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  let u := (192+1)*(p-1)
  change a u+a 192=a (u+192) at hu
  change 74112∣u at hb
  have h0 : 196∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h1 : 198∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h2 : 204∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h3 : 240∣u := index_table hu hb (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have hd : 10186323840∣u := Nat.lcm_dvd h0 (Nat.lcm_dvd h1 (Nat.lcm_dvd h2 (Nat.lcm_dvd h3 (hb))))
  have hc : Checks 10186323840 192 [165,140,136,126,110,98,80,77,63,56,51,40,35,28,21,18,16,14] := by decide +kernel
  have := h.bad.1
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt this) (by decide))) hd hu

theorem prime_descent_range (h : Aligned n p q l V)
    (hv : (V+1).Prime) (hm : ¬Earlier n) : 269≤l+1 ∧ 8156017≤V+1 := by
  rcases h.prime_options hv with hh | ⟨hl,_⟩
  · exact hh
  have he := (h.prime_upper hv).2.2.1
  rcases hl with rfl|rfl
  · exact (hm (h.descend_181 he)).elim
  exact (hm (h.descend_193 he)).elim

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.descend_181
#print axioms A211384Reflect19.Aligned.descend_193
#print axioms A211384Reflect19.Aligned.prime_descent_range
