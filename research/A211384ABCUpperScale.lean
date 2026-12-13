import A211384ABCUpperEquation
import A211384ABCPellUpperSlope

/-!
# The height of the exceptional upper-cube parameter

Fixing a bound for the denominator and numerator of the rational
parameter leaves only finitely many exceptions.
-/

namespace A211384Bridge.UpperPower
open A211384ABC OAI.NumberTheory.ABC Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 10000000000000

private theorem uniform_no_cube (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ d j r : ℕ, 0<d → 0<j → d≤C → j≤C →
      j*r^3+4*d*m^2+j ≠ 2*d*m^3+(j+d)*m := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ d ∈ Finset.Icc 1 C, ∀ j ∈ Finset.Icc 1 C, ∀ r : ℕ,
      j*r^3+4*d*m^2+j ≠ 2*d*m^3+(j+d)*m := by
    apply (Finset.eventually_all ..).mpr
    intro d hd
    apply (Finset.eventually_all ..).mpr
    intro j hj
    exact no_upper_cube (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hj).1
  filter_upwards [h] with m hm d j r hd hj hd' hj'
  exact hm d (Finset.mem_Icc.mpr ⟨hd,hd'⟩) j (Finset.mem_Icc.mpr ⟨hj,hj'⟩) r

private theorem cancel_power {x u v k : ℕ} (hp : 0<u) (hk : k≠0)
    (he : x*u^k=v^k) : ∃ z : ℕ, x=z^k := by
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff hk).mp (show u^k ∣ v^k by rw [←he];exact dvd_mul_left ..)
  refine ⟨z,Nat.eq_of_mul_eq_mul_right (pow_pos hp k) ?_⟩
  rw [he,hz,mul_pow,mul_comm]

theorem transfer_power {H U D R f d I c : ℕ} (hh : 1<H) (hd : 0<d) (hf : 0<f)
    (h₁ : D*U=(H-1)*R*f^6) (h₂ : d*U=(H-1)*I*c^6)
    (h₃ : ∀ t : ℕ, R*D≠t^2) (h₄ : ∀ t : ℕ, R^2*D≠t^3) :
    (∀ t : ℕ, d*I≠t^2) ∧ (∀ t : ℕ, d*I^2≠t^3) := by
  have h : d*R*f^6=D*I*c^6 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<H-1 by omega)
    linear_combination D*h₂-d*h₁
  constructor
  · intro t he
    have h₅ : (R*D)*(d*f^3)^2=(D*t*c^3)^2 := by
      calc
        _ = d*D*(d*R*f^6) := by ring
        _ = _ := by rw [h];linear_combination (D^2*c^6)*he
    obtain ⟨z,hz⟩ := cancel_power (by positivity) (by decide) h₅
    exact h₃ z hz
  · intro t he
    have h₅ : (R^2*D)*(d*f^4)^3=(D*t*c^4)^3 := by
      calc
        _ = d*D*(d*R*f^6)^2 := by ring
        _ = _ := by rw [h];linear_combination (D^3*c^12)*he
    obtain ⟨z,hz⟩ := cancel_power (by positivity) (by decide) h₅
    exact h₄ z hz

theorem cube_scale (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
      let X := a p
      let Y := a (p-1)
      let E := a q
      let H := (a (p^2)-X)/(X*Y)
      a (p^2) < mass (a (p^2)*a (p^2-1)) (X*Y) 5 ^ 10000000000000 ∨
      E^20<X^9 ∨
      ∃ m N d j I c : ℕ, 100≤N ∧ N^1000000 ≤ m ∧ N^25000000≤H ∧
        0<d ∧ d≤N ∧ 0<j ∧ j≤N ∧ 0<I ∧ I≤N ∧
        E+1=m*H ∧ X*H+1=(H+1)*E^2 ∧ (H-1)*j+d*(4*m)=d*(2*m^2+1) ∧
        j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m ∧
        d*I*c^6+d*d*(2*m+1)=d*(d*((r^3+m)^2+m^2)+j) ∧
        (∀ t : ℕ, d*I≠t^2) ∧ (∀ t : ℕ, d*I^2≠t^3) ∧
        (∀ t : ℕ, 2*d*j^2≠t^3 ∧ 2*d*j^2*d*I^2≠t^3 ∧ (2*d*j^2)^2*d*I^2≠t^3) ∧
        (∀ u v : ℕ, 0<u → 0<v → u≤C → v≤C → u*j≠v*d) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (uniform_no_cube C)
  filter_upwards [cube_fresh_half,uniform_scale,eventually_ge_atTop 20,
    eventually_ge_atTop (2*(b+5)^4)] with p hc ht hp₀ hp₁ hp hu q r hq hpq hr hE X Y E H
  by_cases hmass : a (p^2) < mass (a (p^2)*a (p^2-1)) (X*Y) 5 ^ 10000000000000
  · exact .inl hmass
  obtain ⟨H',_,_,_,_,hw,_,_,_,_,_,hs⟩ := (hc hp hu q r hq hpq hr hE).resolve_left
    fun h => hmass (h.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hX := A211384ABC.pos p hp.pos
  have hY := A211384ABC.pos (p-1) (by omega)
  have hH : H=H' := by
    unfold H X Y
    rw [hw.ha,mul_add,mul_one,←mul_assoc,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hX hY)]
  subst H'
  right
  rcases hs with hs|⟨m,f,hm,he,_,_,hs,hv,hl,_,_,_,hf,_,hf₁,hf₂,hf₃⟩
  · exact .inl hs
  right
  obtain ⟨N,d,_,_,I,c,hn,hn',_,_,_,hx,_,_,_,hxu,hd,hd',_,_,_,_,hi',hi⟩ :=
    (ht hp hu).resolve_left hmass
  have he₀ : 0<E := A211384ABC.pos q hq.pos
  have h₀ : b+5 ≤ m := by
    have h₁ : H ≤ m^3 := by
      by_contra! h
      have h₂ := lmono (pow_pos hm _) h.le
      rw [lpow] at h₂
      norm_num at h₂
      linarith only [hl,h₂,lpos hw.hh]
    have h₂ : (b+5)^4≤q := by omega
    apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
    calc
      _ ≤ E := h₂.trans (increasing.id_le q)
      _ ≤ m*H := by omega
      _ ≤ m*m^3 := Nat.mul_le_mul_left _ h₁
      _ = _ := by ring
  obtain ⟨j,hj,hj₀,hr₁,hr₂⟩ := lower_equation hw.hh (by omega) he hx hv hd hi
  obtain ⟨hj',hn₀⟩ := denominator_size hn hn' hw.hh he he₀ hs hxu hd' hj₀ hl hm
  have hn₁ : N≤N^4 := Nat.le_self_pow (by decide) _
  have hi₀ : 0<I := by
    have h₁ : 0<(H-1)*I*c^6 := by rw [←hi];positivity
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h₁)
  obtain ⟨ht₁,ht₂⟩ := transfer_power hw.hh hd hf hf₁ hi hf₂ hf₃
  rw [hE] at hr₁ hr₂
  refine ⟨m,N^4,d,j,I,c,by omega,hn₀,by rw [←pow_mul];exact hn',
    hd,by omega,hj,hj',hi₀,by omega,he,hv,hj₀,hr₁,hr₂,ht₁,ht₂,?_,?_⟩
  · have hs : (N^4)^2000 ≤ m :=
      (Nat.pow_le_pow_right (show 0<N^4 by omega) (by decide : 2000≤1000000)).trans hn₀
    exact slope_obstruction (by omega) hs hd (by omega) hj hj' hd (by omega)
      hi₀ (by omega) hr₁ hr₂
  intro u v hu hv hu' hv' heq
  apply hb m (by omega) u v r hu hv hu' hv'
  apply Nat.eq_of_mul_eq_mul_left hd
  linear_combination u*hr₁ - (r^3+1)*heq + m*heq

#print axioms cube_scale
end A211384Bridge.UpperPower
