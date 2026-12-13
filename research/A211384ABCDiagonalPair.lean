import A211384ABCDiagonalApply
import A211384ABCRadPair

/-!
# Repetition within the two factors of the next term

Even when the doubling ratios coincide, repetition between factors
cannot account for the full radical loss.
-/

namespace A211384Bridge
open A211384ABC OAI.NumberTheory.ABC Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000000000000

private theorem two_factors {X P E W : ℕ}
    (hx : 0<X) (hw : 0<W) (he : 0<E) (hp : P=E*W) (h₁ : X<P)
    (h₂ : P≤2*X) (h₃ : W≤4*E)
    (hl : 1000000000*L 2≤L X)
    (hs : (radical E)^100000000 < E^99999999 ∨ (radical E*radical W)^25 < X^24) :
    (radical E * radical W)^500000000 < X^499999999 := by
  by_contra! h
  have h₀ := lmono (pow_pos hx _) h
  rw [lpow,lpow,lmul (rad_pos he) (rad_pos hw)] at h₀
  norm_num at h₀
  have h₄ := lmono hx h₁.le
  have h₅ := lmono (hx.trans h₁) h₂
  rw [hp,lmul he hw] at h₄
  rw [hp,lmul he hw,lmul (by decide) hx] at h₅
  have h₆ := lmono hw h₃
  rw [lmul (by decide) he,show L 4=2*L 2 by simpa using lpow 2 2] at h₆
  rcases hs with hs|hs
  · have h₇ := lmono (pow_pos (rad_pos he) _) hs.le
    rw [lpow,lpow] at h₇
    norm_num at h₇
    linarith only [hl,h₀,h₄,h₅,h₆,h₇,rad_le hw,lpos (by decide : 1<(2:ℕ))]
  have h₇ := lmono (pow_pos (Nat.mul_pos (rad_pos he) (rad_pos hw)) _) hs.le
  rw [lpow,lpow,lmul (rad_pos he) (rad_pos hw)] at h₇
  norm_num at h₇
  linarith only [hl,h₀,h₇,lpos (by decide : 1<(2:ℕ))]

theorem repeated_pair :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
      let E := a q
      let W := a (p+1)/E
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        (radical E * radical W)^500000000 < (a p)^499999999 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [diagonal_repeated,radical_pair,
    h.eventually (eventually_ge_atTop (1000000000*L 2)),eventually_ge_atTop 20]
    with p hd hr ht hp₀ hp hu q hq hpq E W
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000
  · exact .inl hm
  right
  let K := a (p-1)/a (q-1)
  have hx := pos p hp.pos
  have he := pos q hq.pos
  have hw : a (p+1)=E*W := (Nat.mul_div_cancel' (term_dvd
    (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..))).symm
  have hw₀ : 0<W := Nat.pos_of_mul_pos_left (show 0<E*W from hw ▸ pos _ (by omega))
  have hl := le_trans (show 1000000000*L 2≤L p from ht) (lmono hp.pos (increasing.id_le p))
  rcases eq_or_ne K W with heq|hne
  · have hk : a (p-1)=W*a (q-1) := by
      rw [←heq,mul_comm K,Nat.mul_div_cancel' (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
    have hw' : a (p+1)=a (p-1)+W := by
      rw [hw,hk,show E=a (q-1)+1 from OMA.A211384.prime_increment q (by omega) hq]
      ring
    have h₀ : W≤a (p-1) := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (pos _ (by omega))
    have h₁ := OMA.A211384.prime_increment p (by omega) hp
    have h₂ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    exact two_factors hx hw₀ he hw (increasing (by omega)) (by omega) (by omega) hl
      (.inl ((hd hp hu q hq hpq heq).resolve_left hm))
  have h₀ := ((hr q hpq hq hp hu).resolve_left (fun h' => hm
    (h'.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide))))).2.2.2 hne
  by_contra! ha
  have h₁ := lmono (pow_pos (Nat.mul_pos (rad_pos he) (rad_pos hw₀)) _) h₀.le
  have h₂ := lmono (pow_pos hx _) ha
  rw [lpow,lpow] at h₁ h₂
  norm_num at h₁ h₂
  linarith only [h₁,h₂,hl,lpos (by decide : 1<(2:ℕ))]

#print axioms repeated_pair
end A211384Bridge
