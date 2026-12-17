import A211384Bit19Cost
import A211384Bit19Data

/-!
# Certified numerical hypotheses on the 257 weights
-/
noncomputable section
namespace A211384Bit19

open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

def common : ℕ := 118259538282027234316224000

set_option maxHeartbeats 1800000000
set_option maxRecDepth 50000

theorem partial_clean (L : List Row) (u i : ℕ)
    (h₁ : clean ((L.drop i).take u)) (h₂ : clean (L.drop (i+u))) : clean (L.drop i) := by
  have aux {S T : List Row} (hs : clean S) (ht : clean T) : clean (S++T) := by
    induction S with
    | nil => exact ht
    | cons r S ih =>
      simp only [clean,Bool.and_eq_true] at hs
      simp only [List.cons_append,clean,hs.1,ih hs.2,Bool.and_self]
  rw [←List.drop_drop] at h₂
  simpa only [List.take_append_drop] using aux h₁ h₂

private theorem checked_0 : clean ((data.drop 0).take 4) := by decide +kernel
private theorem checked_4 : clean ((data.drop 4).take 4) := by decide +kernel
private theorem checked_8 : clean ((data.drop 8).take 4) := by decide +kernel
private theorem checked_12 : clean ((data.drop 12).take 4) := by decide +kernel
private theorem checked_16 : clean ((data.drop 16).take 4) := by decide +kernel
private theorem checked_20 : clean ((data.drop 20).take 4) := by decide +kernel
private theorem checked_24 : clean ((data.drop 24).take 4) := by decide +kernel
private theorem checked_28 : clean ((data.drop 28).take 4) := by decide +kernel
private theorem checked_32 : clean ((data.drop 32).take 4) := by decide +kernel
private theorem checked_36 : clean ((data.drop 36).take 4) := by decide +kernel
private theorem checked_40 : clean ((data.drop 40).take 4) := by decide +kernel
private theorem checked_44 : clean ((data.drop 44).take 4) := by decide +kernel
private theorem checked_48 : clean ((data.drop 48).take 4) := by decide +kernel
private theorem checked_52 : clean ((data.drop 52).take 4) := by decide +kernel
private theorem checked_56 : clean ((data.drop 56).take 4) := by decide +kernel
private theorem checked_60 : clean ((data.drop 60).take 4) := by decide +kernel
private theorem checked_64 : clean ((data.drop 64).take 4) := by decide +kernel
private theorem checked_68 : clean ((data.drop 68).take 4) := by decide +kernel
private theorem checked_72 : clean ((data.drop 72).take 4) := by decide +kernel
private theorem checked_76 : clean ((data.drop 76).take 4) := by decide +kernel
private theorem checked_80 : clean ((data.drop 80).take 4) := by decide +kernel
private theorem checked_84 : clean ((data.drop 84).take 4) := by decide +kernel
private theorem checked_88 : clean ((data.drop 88).take 4) := by decide +kernel
private theorem checked_92 : clean ((data.drop 92).take 4) := by decide +kernel
private theorem checked_96 : clean ((data.drop 96).take 4) := by decide +kernel
private theorem checked_100 : clean ((data.drop 100).take 4) := by decide +kernel
private theorem checked_104 : clean ((data.drop 104).take 4) := by decide +kernel
private theorem checked_108 : clean ((data.drop 108).take 4) := by decide +kernel
private theorem checked_112 : clean ((data.drop 112).take 4) := by decide +kernel
private theorem checked_116 : clean ((data.drop 116).take 4) := by decide +kernel
private theorem checked_120 : clean ((data.drop 120).take 4) := by decide +kernel
private theorem checked_124 : clean ((data.drop 124).take 4) := by decide +kernel
private theorem checked_128 : clean ((data.drop 128).take 4) := by decide +kernel
private theorem checked_132 : clean ((data.drop 132).take 4) := by decide +kernel
private theorem checked_136 : clean ((data.drop 136).take 4) := by decide +kernel
private theorem checked_140 : clean ((data.drop 140).take 4) := by decide +kernel
private theorem checked_144 : clean ((data.drop 144).take 4) := by decide +kernel
private theorem checked_148 : clean ((data.drop 148).take 4) := by decide +kernel
private theorem checked_152 : clean ((data.drop 152).take 4) := by decide +kernel
private theorem checked_156 : clean ((data.drop 156).take 4) := by decide +kernel
private theorem checked_160 : clean ((data.drop 160).take 4) := by decide +kernel
private theorem checked_164 : clean ((data.drop 164).take 4) := by decide +kernel
private theorem checked_168 : clean ((data.drop 168).take 4) := by decide +kernel
private theorem checked_172 : clean ((data.drop 172).take 4) := by decide +kernel
private theorem checked_176 : clean ((data.drop 176).take 4) := by decide +kernel
private theorem checked_180 : clean ((data.drop 180).take 4) := by decide +kernel
private theorem checked_184 : clean ((data.drop 184).take 4) := by decide +kernel
private theorem checked_188 : clean ((data.drop 188).take 4) := by decide +kernel
private theorem checked_192 : clean ((data.drop 192).take 4) := by decide +kernel
private theorem checked_196 : clean ((data.drop 196).take 4) := by decide +kernel
private theorem checked_200 : clean ((data.drop 200).take 4) := by decide +kernel
private theorem checked_204 : clean ((data.drop 204).take 4) := by decide +kernel
private theorem checked_208 : clean ((data.drop 208).take 4) := by decide +kernel
private theorem checked_212 : clean ((data.drop 212).take 4) := by decide +kernel
private theorem checked_216 : clean ((data.drop 216).take 4) := by decide +kernel
private theorem checked_220 : clean ((data.drop 220).take 4) := by decide +kernel
private theorem checked_224 : clean ((data.drop 224).take 4) := by decide +kernel
private theorem checked_228 : clean ((data.drop 228).take 4) := by decide +kernel
private theorem checked_232 : clean ((data.drop 232).take 4) := by decide +kernel
private theorem checked_236 : clean ((data.drop 236).take 4) := by decide +kernel
private theorem checked_240 : clean ((data.drop 240).take 4) := by decide +kernel
private theorem checked_244 : clean ((data.drop 244).take 4) := by decide +kernel
private theorem checked_248 : clean ((data.drop 248).take 4) := by decide +kernel
private theorem checked_252 : clean ((data.drop 252).take 4) := by decide +kernel
private theorem checked_256 : clean ((data.drop 256).take 4) := by decide +kernel

private theorem complete : clean (data.drop 260) := by decide +kernel
private theorem tail_256 : clean (data.drop 256) :=
  partial_clean data 4 256 checked_256 complete
private theorem tail_252 : clean (data.drop 252) :=
  partial_clean data 4 252 checked_252 tail_256
private theorem tail_248 : clean (data.drop 248) :=
  partial_clean data 4 248 checked_248 tail_252
private theorem tail_244 : clean (data.drop 244) :=
  partial_clean data 4 244 checked_244 tail_248
private theorem tail_240 : clean (data.drop 240) :=
  partial_clean data 4 240 checked_240 tail_244
private theorem tail_236 : clean (data.drop 236) :=
  partial_clean data 4 236 checked_236 tail_240
private theorem tail_232 : clean (data.drop 232) :=
  partial_clean data 4 232 checked_232 tail_236
private theorem tail_228 : clean (data.drop 228) :=
  partial_clean data 4 228 checked_228 tail_232
private theorem tail_224 : clean (data.drop 224) :=
  partial_clean data 4 224 checked_224 tail_228
private theorem tail_220 : clean (data.drop 220) :=
  partial_clean data 4 220 checked_220 tail_224
private theorem tail_216 : clean (data.drop 216) :=
  partial_clean data 4 216 checked_216 tail_220
private theorem tail_212 : clean (data.drop 212) :=
  partial_clean data 4 212 checked_212 tail_216
private theorem tail_208 : clean (data.drop 208) :=
  partial_clean data 4 208 checked_208 tail_212
private theorem tail_204 : clean (data.drop 204) :=
  partial_clean data 4 204 checked_204 tail_208
private theorem tail_200 : clean (data.drop 200) :=
  partial_clean data 4 200 checked_200 tail_204
private theorem tail_196 : clean (data.drop 196) :=
  partial_clean data 4 196 checked_196 tail_200
private theorem tail_192 : clean (data.drop 192) :=
  partial_clean data 4 192 checked_192 tail_196
private theorem tail_188 : clean (data.drop 188) :=
  partial_clean data 4 188 checked_188 tail_192
private theorem tail_184 : clean (data.drop 184) :=
  partial_clean data 4 184 checked_184 tail_188
private theorem tail_180 : clean (data.drop 180) :=
  partial_clean data 4 180 checked_180 tail_184
private theorem tail_176 : clean (data.drop 176) :=
  partial_clean data 4 176 checked_176 tail_180
private theorem tail_172 : clean (data.drop 172) :=
  partial_clean data 4 172 checked_172 tail_176
private theorem tail_168 : clean (data.drop 168) :=
  partial_clean data 4 168 checked_168 tail_172
private theorem tail_164 : clean (data.drop 164) :=
  partial_clean data 4 164 checked_164 tail_168
private theorem tail_160 : clean (data.drop 160) :=
  partial_clean data 4 160 checked_160 tail_164
private theorem tail_156 : clean (data.drop 156) :=
  partial_clean data 4 156 checked_156 tail_160
private theorem tail_152 : clean (data.drop 152) :=
  partial_clean data 4 152 checked_152 tail_156
private theorem tail_148 : clean (data.drop 148) :=
  partial_clean data 4 148 checked_148 tail_152
private theorem tail_144 : clean (data.drop 144) :=
  partial_clean data 4 144 checked_144 tail_148
private theorem tail_140 : clean (data.drop 140) :=
  partial_clean data 4 140 checked_140 tail_144
private theorem tail_136 : clean (data.drop 136) :=
  partial_clean data 4 136 checked_136 tail_140
private theorem tail_132 : clean (data.drop 132) :=
  partial_clean data 4 132 checked_132 tail_136
private theorem tail_128 : clean (data.drop 128) :=
  partial_clean data 4 128 checked_128 tail_132
private theorem tail_124 : clean (data.drop 124) :=
  partial_clean data 4 124 checked_124 tail_128
private theorem tail_120 : clean (data.drop 120) :=
  partial_clean data 4 120 checked_120 tail_124
private theorem tail_116 : clean (data.drop 116) :=
  partial_clean data 4 116 checked_116 tail_120
private theorem tail_112 : clean (data.drop 112) :=
  partial_clean data 4 112 checked_112 tail_116
private theorem tail_108 : clean (data.drop 108) :=
  partial_clean data 4 108 checked_108 tail_112
private theorem tail_104 : clean (data.drop 104) :=
  partial_clean data 4 104 checked_104 tail_108
private theorem tail_100 : clean (data.drop 100) :=
  partial_clean data 4 100 checked_100 tail_104
private theorem tail_96 : clean (data.drop 96) :=
  partial_clean data 4 96 checked_96 tail_100
private theorem tail_92 : clean (data.drop 92) :=
  partial_clean data 4 92 checked_92 tail_96
private theorem tail_88 : clean (data.drop 88) :=
  partial_clean data 4 88 checked_88 tail_92
private theorem tail_84 : clean (data.drop 84) :=
  partial_clean data 4 84 checked_84 tail_88
private theorem tail_80 : clean (data.drop 80) :=
  partial_clean data 4 80 checked_80 tail_84
private theorem tail_76 : clean (data.drop 76) :=
  partial_clean data 4 76 checked_76 tail_80
private theorem tail_72 : clean (data.drop 72) :=
  partial_clean data 4 72 checked_72 tail_76
private theorem tail_68 : clean (data.drop 68) :=
  partial_clean data 4 68 checked_68 tail_72
private theorem tail_64 : clean (data.drop 64) :=
  partial_clean data 4 64 checked_64 tail_68
private theorem tail_60 : clean (data.drop 60) :=
  partial_clean data 4 60 checked_60 tail_64
private theorem tail_56 : clean (data.drop 56) :=
  partial_clean data 4 56 checked_56 tail_60
private theorem tail_52 : clean (data.drop 52) :=
  partial_clean data 4 52 checked_52 tail_56
private theorem tail_48 : clean (data.drop 48) :=
  partial_clean data 4 48 checked_48 tail_52
private theorem tail_44 : clean (data.drop 44) :=
  partial_clean data 4 44 checked_44 tail_48
private theorem tail_40 : clean (data.drop 40) :=
  partial_clean data 4 40 checked_40 tail_44
private theorem tail_36 : clean (data.drop 36) :=
  partial_clean data 4 36 checked_36 tail_40
private theorem tail_32 : clean (data.drop 32) :=
  partial_clean data 4 32 checked_32 tail_36
private theorem tail_28 : clean (data.drop 28) :=
  partial_clean data 4 28 checked_28 tail_32
private theorem tail_24 : clean (data.drop 24) :=
  partial_clean data 4 24 checked_24 tail_28
private theorem tail_20 : clean (data.drop 20) :=
  partial_clean data 4 20 checked_20 tail_24
private theorem tail_16 : clean (data.drop 16) :=
  partial_clean data 4 16 checked_16 tail_20
private theorem tail_12 : clean (data.drop 12) :=
  partial_clean data 4 12 checked_12 tail_16
private theorem tail_8 : clean (data.drop 8) :=
  partial_clean data 4 8 checked_8 tail_12
private theorem tail_4 : clean (data.drop 4) :=
  partial_clean data 4 4 checked_4 tail_8
private theorem tail_0 : clean (data.drop 0) :=
  partial_clean data 4 0 checked_0 tail_4

theorem clean_data : clean data := by simpa only [List.drop_zero] using tail_0


theorem bounds :
    bias data=shift ∧ bias data+totalCap data<base ∧ totalCap data≤22841700000 ∧
    divides common (posRows data) ∧ divides common (negRows data) ∧
    127126*common + A211384Short.size common (negRows data) ≤
      A211384Short.size common (posRows data) ∧
    3*coeff (posRows data) + 3*coeff (negRows data) + 2*offsetSum data ≤ 10^15 := by
  decide +kernel

end A211384Bit19
#print axioms A211384Bit19.clean_data
#print axioms A211384Bit19.bounds
