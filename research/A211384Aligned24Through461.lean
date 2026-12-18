import A211384Aligned24Transfer

/-!
# Forced descent at every remaining prime cofactor below 509
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem descend_269 (h : Aligned n p q 268 V) (he : V=a 268) : Earlier n := by
  have hs : Shifts 144184 268
      [(402,144184,1),(272,216276,1),(270,1225564,432552),(280,432552,1),(273,504644,1)] 60224214960 := by decide +kernel
  have hc : Checks 60224214960 268
      [252,221,201,180,156,140,134,126,108,102,80,78,72,63,56,51,39,34,26,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_271 (h : Aligned n p q 270 V) (he : V=a 270) : Earlier n := by
  have hs : Shifts 146340 270
      [(288,73170,1),(285,585360,1),(273,1390230,1)] 2024174880 := by decide +kernel
  have hc : Checks 2024174880 270
      [260,240,210,195,168,144,140,135,126,108,95,78,72,63,56,52,42,36,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_277 (h : Aligned n p q 276 V) (he : V=a 276) : Earlier n := by
  have hs : Shifts 152904 276
      [(280,152904,1),(285,1070328,1),(288,535164,1),(294,229356,1),(320,229356,1),(300,305808,1),(384,611616,1)] 170824348800 := by decide +kernel
  have hc : Checks 2220716534400 276
      [260,240,210,192,168,144,138,130,120,105,90,78,72,63,56,52,42,36,28,21,18,16,14] := by decide +kernel
  have ht : Shift 170824348800 266 273 1223232 1 := by decide +kernel
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  have hd := hs.sound hb hu
  have hh : a 276≤2*a 266 := by
    rw [←table_eq 276 (by decide) (by decide),←table_eq 266 (by decide) (by decide)]
    decide +kernel
  have hv := narrow hu (by decide : 266<276)
    (dvd_trans (by decide : 266∣170824348800) hd) hh
  have hz : 2220716534400∣(276+1)*(p-1) := Nat.lcm_dvd hd (ht.sound hd hv)
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide))) hz hu


theorem descend_281 (h : Aligned n p q 280 V) (he : V=a 280) : Earlier n := by
  have hs : Shifts 157360 280
      [(294,78680,1),(308,157360,1),(297,472080,1)] 327151440 := by decide +kernel
  have hc : Checks 327151440 280
      [264,240,210,196,165,140,135,126,108,98,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_311 (h : Aligned n p q 310 V) (he : V=a 310) : Earlier n := by
  have hs : Shifts 192820 310
      [(341,96410,1),(315,1060510,1),(320,289230,1),(324,289230,1)] 19241893440 := by decide +kernel
  have hc : Checks 19241893440 310
      [288,264,240,210,192,162,140,135,126,108,96,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_331 (h : Aligned n p q 330 V) (he : V=a 330) : Earlier n := by
  have hs : Shifts 218460 330
      [(336,109230,1),(360,109230,1),(378,109230,1)] 55051920 := by decide +kernel
  have hc : Checks 55051920 330
      [308,280,264,240,210,198,176,154,140,135,126,108,99,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_337 (h : Aligned n p q 336 V) (he : V=a 336) : Earlier n := by
  have hs : Shifts 226464 336
      [(360,113232,1),(340,1698480,1),(364,113232,1)] 750728160 := by decide +kernel
  have hc : Checks 750728160 336
      [312,288,272,255,234,204,180,156,140,136,126,112,102,80,78,72,63,56,51,39,34,26,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_397 (h : Aligned n p q 396 V) (he : V=a 396) : Earlier n := by
  have hs : Shifts 314424 396
      [(432,157212,1),(399,628848,1),(408,1100484,1),(420,157212,1)] 21327379920 := by decide +kernel
  have hc : Checks 21327379920 396
      [378,374,340,308,280,264,240,210,198,176,152,140,135,126,108,95,80,77,63,56,51,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_401 (h : Aligned n p q 400 V) (he : V=a 400) : Earlier n := by
  have hs : Shifts 320800 400
      [(480,160400,1),(440,481200,1),(420,481200,1),(432,481200,1),(414,1443600,1)] 15339693600 := by decide +kernel
  have hc : Checks 15339693600 400
      [378,368,330,308,276,264,240,210,198,175,150,140,135,126,108,96,80,77,63,56,54,44,40,35,27,18,16,14] := by decide +kernel
  exact h.certify he hs hc


theorem descend_461 (h : Aligned n p q 460 V) (he : V=a 460) : Earlier n := by
  have hs : Shifts 424120 460
      [(483,424120,1),(462,1484420,636180),(528,636180,1),(495,636180,1)] 587830320 := by decide +kernel
  have hc : Checks 587830320 460
      [440,396,385,368,330,308,276,264,240,210,198,176,154,140,138,132,120,105,90,80,77,63,56,55,45,40,35,28,21,18,16,14] := by decide +kernel
  exact h.certify he hs hc

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.descend_269
#print axioms A211384Reflect19.Aligned.descend_271
#print axioms A211384Reflect19.Aligned.descend_277
#print axioms A211384Reflect19.Aligned.descend_281
#print axioms A211384Reflect19.Aligned.descend_311
#print axioms A211384Reflect19.Aligned.descend_331
#print axioms A211384Reflect19.Aligned.descend_337
#print axioms A211384Reflect19.Aligned.descend_397
#print axioms A211384Reflect19.Aligned.descend_401
#print axioms A211384Reflect19.Aligned.descend_461
