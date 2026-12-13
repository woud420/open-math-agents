import A211384BridgeFourthBound

/-!
# The prime fourth-power case at the upper half-index

If a(q)=r⁴ with r prime, small multiplicity-five mass gives a(q)<X^0.5554.
The arithmetic inequality holds whenever u²−1 divides Y and u³ divides V
with u coprime to H+1.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2300000
set_option exponentiation.threshold 10000000000000

theorem fourth {X Y u H N D B Z : ℕ} (hn : 100≤N) (hn' : N^100000000≤H)
    (hx : X=Y+1) (hh : 1<H) (hl : 100000*L 2≤L H)
    (hx₁ : H^3≤N*X) (hx₂ : X≤N*H^3) (hd : 0<D) (hd' : D≤N)
    (hv : D*(X*H+1)=(H+1)*B*Z^6)
    (he : 1<u) (hf : u^2-1 ∣ Y)
    (hc : u.Coprime (H+1)) (he' : u^3 ∣ X*H+1) :
    (u^2)^5000<X^2777 := by
  by_contra! hs
  have hH : 0<H := by omega
  have hN : 0<N := by omega
  have hX : 0<X := by omega
  have hE : 0<u := by omega
  have h₀ := lmono (pow_pos hN 100000000) hn'
  have h₁ := lmono (pow_pos hH 3) hx₁
  have h₂ := lmono hX hx₂
  have h₃ := lmono (pow_pos hX 2777) hs
  rw [lpow] at h₀
  rw [lpow,lmul hN hX] at h₁
  rw [lmul hN (pow_pos hH _),lpow] at h₂
  rw [lpow,lpow,lpow] at h₃
  norm_num at h₀ h₁ h₂ h₃
  have h₄ : u^3 ∣ B*Z^6 := by
    apply (hc.pow_left 3).dvd_of_dvd_mul_left
    rw [←mul_assoc,←hv]
    exact dvd_mul_of_dvd_right he' _
  obtain ⟨n,h₅⟩ := h₄
  rw [mul_assoc (H+1),h₅,mul_comm (u^3),←mul_assoc] at hv
  have h₆ : 0<n := by
    by_contra! ht
    rw [show n=0 by omega] at hv
    simp [hd.ne'] at hv
  obtain ⟨K,hK⟩ := hf
  have h₇ : Fourth.Big u X H D n :=
    ⟨hh,hX,hd,he,h₆,hl,by linarith only [h₀,h₂,lpos hh],
      by linarith only [h₀,lmono hd hd',lpos hh],
      by linarith only [h₀,h₁,h₃,lpos hh],hv⟩
  have h₈ := one_lt_pow₀ he (by decide : 2≠0)
  exact Fourth.large h₇ (show 0<u^2-1 by omega) (by omega)
    (show X=K*(u^2-1)+1 by rw [mul_comm K,←hK,hx])

theorem fourth_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^4 →
        let X := a p
        let Y := a (p-1)
        let E := a q
        let A := a (p^2)
        let B := a (p^2-1)
        A < mass (A*B) (X*Y) 5 ^ 10000000000000 ∨
          ∃ H G P R D : ℕ, Covered p H G P R D ∧
            E^5000<X^2777 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [covered,h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2)),eventually_ge_atTop 5]
    with p hw ht hl hp₀ hp hu q r hq hpq hr he X Y E A B
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  have hm' : ¬large_five p := fun h' => hm (h'.trans_le
    (Nat.pow_le_pow_right (mass_pos ..) (by decide : 20000≤10000000000000)))
  obtain ⟨H,G,P,R,D,hw⟩ := (hw hp hu).resolve_left hm'
  have h₀ : L p ≤ L X := lmono hp.pos (increasing.id_le p)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy : 0<Y := A211384ABC.pos _ (by omega)
  have hq₀ : 3≤q := by omega
  obtain ⟨N,D',K,Z,_,_,hn,hn',_,hx₁,hx₂,hd,hd',_,_,_,hv,_,_⟩ :=
    fine_scale hx hy hw.hh hw.ha hw.hb (ht.trans h₀) (hl.trans h₀) hm
      (m:=1) (by rw [one_pow];exact hw.hh.le)
  obtain ⟨_,_,_,_,_,h₂,_,h₃⟩ := hw.half_fresh hp hq hq₀ hpq hr (by decide) he
  have h₄ : H+1 ∣ H^2-1 := by
    rw [show H^2-1=(H+1)*(H-1) by simpa using Nat.pow_two_sub_pow_two H 1]
    exact dvd_mul_right ..
  have h₅ : (r^2).Coprime (H+1) :=
    (hr.coprime_iff_not_dvd.mpr fun hd => h₂ (hd.trans h₄)).pow_left 2
  have h₆ : (r^2)^3 ∣ X*H+1 := by
    rw [←pow_mul]
    have h₇ := Nat.ordProj_dvd (a p*H+1) r
    rw [h₃] at h₇
    exact h₇
  have h₇ : E=(r^2)^2 := by rw [←pow_mul];exact he
  have hf : (r^2)^2-1 ∣ Y := by
    rw [←h₇,show E=a (q-1)+1 from OMA.A211384.prime_increment q hq₀ hq,Nat.add_sub_cancel]
    exact term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  rw [h₇]
  exact .inr ⟨H,G,P,R,D,hw,fourth hn hn' hx hw.hh hw.high hx₁ hx₂ hd hd' hv
    (one_lt_pow₀ hr.one_lt (by decide)) hf h₅ h₆⟩

#print axioms fourth_half

end A211384Bridge
