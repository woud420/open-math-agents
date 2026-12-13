import A211384BridgeNonexactSize
import A211384ABCFine

/-!
# A stronger estimate for the nonexact cube branch

Use the tighter multiplicity-five threshold to apply the discriminant
test. It gives a(q)^2500<a(p)^1041 unless the upper factor is exactly
(H+1)a(q)^2. The bound applies to every square divisor E² of XH+1
coprime to H+1 with E−1 dividing Y.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2300000
set_option exponentiation.threshold 10000000000000

theorem upper_exact {X Y E H N D B Z J C : ℕ} (hn : 100≤N) (hn' : N^100000000≤H)
    (hx : X=Y+1) (hh : 1<H) (hl : 100000*L 2≤L H)
    (hx₁ : H^3≤N*X) (hx₂ : X≤N*H^3) (hd : 0<D) (hd' : D≤N)
    (hv : D*(X*H+1)=(H+1)*B*Z^6) (hu : D*(Y*H+1)=(H-1)*J*C^6)
    (he : 1<E) (hf : E-1 ∣ Y)
    (hc : E.Coprime (H+1)) (he' : E^2 ∣ X*H+1) :
    E^2500<X^1041 ∨ X*H+1=(H+1)*E^2 := by
  by_cases hs : E^2500<X^1041
  · exact .inl hs
  right
  have hH : 0<H := by omega
  have hN : 0<N := by omega
  have hX : 0<X := by omega
  have hE : 0<E := by omega
  have h₀ := lmono (pow_pos hN 100000000) hn'
  have h₁ := lmono (pow_pos hH 3) hx₁
  have h₂ := lmono hX hx₂
  have h₃ := lmono (pow_pos hX 1041) (le_of_not_gt hs)
  rw [lpow] at h₀
  rw [lpow,lmul hN hX] at h₁
  rw [lmul hN (pow_pos hH _),lpow] at h₂
  rw [lpow,lpow] at h₃
  norm_num at h₀ h₁ h₂ h₃
  have h₄ : UpperRemainder.Big E X H D :=
    ⟨hh,hX,hd,hE,hl,by linarith only [h₀,h₂,lpos hh],
      by linarith only [h₀,lmono hd hd',lpos hh],
      by linarith only [h₀,h₁,h₃,lpos hh]⟩
  have h₅ : H-1 ∣ D*X := by
    have h₅ : H-1 ∣ D*(Y*H+1) := by rw [hu,mul_assoc];exact dvd_mul_right ..
    apply (Nat.dvd_add_right (dvd_mul_right (H-1) (D*Y))).mp
    rw [show (H-1)*(D*Y)+D*X=D*(Y*H+1) by
      rw [hx]
      have ha : H-1+1=H := by omega
      linear_combination D*Y*ha]
    exact h₅
  have h₆ : E^2 ∣ B*Z^6 := by
    apply (hc.pow_left 2).dvd_of_dvd_mul_left
    rw [←mul_assoc,←hv]
    exact dvd_mul_of_dvd_right he' _
  obtain ⟨n,hn⟩ := h₆
  rw [mul_assoc (H+1),hn,mul_comm (E^2),←mul_assoc] at hv
  obtain ⟨K,hK⟩ := hf
  have h₇ := UpperRemainder.exact h₄ (show E=E-1+1 by omega) (by omega)
    (show X=K*(E-1)+1 by rw [mul_comm K,←hK,hx]) h₅ hv
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [hv,h₇]
  ring

namespace Covered
variable {p H G P R D q r : ℕ}

theorem cubes (h : Covered p H G P R D) (hp : p.Prime)
    (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^3) :
    (a q).Coprime (H+1) ∧ (a q)^2 ∣ a p*H+1 := by
  obtain ⟨_,_,_,_,_,h₀,_,h₁⟩ := h.half_fresh hp hq hq₀ hpq hr (by decide) he
  have h₂ : H+1 ∣ H^2-1 := by
    rw [show H^2-1=(H+1)*(H-1) by simpa using Nat.pow_two_sub_pow_two H 1]
    exact dvd_mul_right ..
  rw [he,←pow_mul]
  refine ⟨(hr.coprime_iff_not_dvd.mpr fun hd => h₀ (hd.trans h₂)).pow_left 3,?_⟩
  have h₃ := Nat.ordProj_dvd (a p*H+1) r
  rw [h₁] at h₃
  exact h₃

end Covered

theorem cube_nonexact :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
        let X := a p
        let Y := a (p-1)
        let E := a q
        let A := a (p^2)
        let B := a (p^2-1)
        A < mass (A*B) (X*Y) 5 ^ 10000000000000 ∨
          ∃ H G P R D : ℕ, Covered p H G P R D ∧
            (E^2500<X^1041 ∨ X*H+1=(H+1)*E^2) := by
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
  obtain ⟨N,D',K,Z,J,C,hn,hn',_,hx₁,hx₂,hd,hd',_,_,_,hv,_,hu'⟩ :=
    fine_scale hx hy hw.hh hw.ha hw.hb (ht.trans h₀) (hl.trans h₀) hm
      (m:=1) (by rw [one_pow];exact hw.hh.le)
  obtain ⟨hc,he'⟩ := hw.cubes hp hq hq₀ hpq hr he
  have hf : E-1 ∣ Y := by
    rw [show E=a (q-1)+1 from OMA.A211384.prime_increment q hq₀ hq,Nat.add_sub_cancel]
    exact term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  have hE : 1<E := (show 1<q by omega).trans_le (increasing.id_le q)
  exact .inr ⟨H,G,P,R,D,hw,upper_exact hn hn' hx hw.hh hw.high hx₁ hx₂ hd hd' hv hu' hE hf hc he'⟩

#print axioms cube_nonexact

end A211384Bridge
