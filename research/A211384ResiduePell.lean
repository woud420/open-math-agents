import A211384ResidueDisparity

/-!
# A parity obstruction for the factor equation

The two equations b²±d = a² + dab transform into one another by
(a,b) ↦ (b,a+db). When d is odd and divisible by 3, each such step
adds d to the product modulo 9. Simultaneously the three possible
parity pairs cycle. In particular odd a,b force ab ≡ 1 modulo 9.
-/

namespace A211384ResiduePell
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private def Cycle (d a b : ℕ) : Prop :=
  (a%2=1 ∧ b%2=1 ∧ a*b%9=1) ∨
  (a%2=1 ∧ b%2=0 ∧ a*b%9=(1+d)%9) ∨
  (a%2=0 ∧ b%2=1 ∧ a*b%9=(1+2*d)%9)

private theorem advance {d a b : ℕ} (hd : 3 ∣ d) (ho : d%2=1)
    (hb : ¬3 ∣ b) (hc : Cycle d a b) : Cycle d b (a+d*b) := by
  have h₁ : (a+d*b)%2 = (a+b)%2 := by
    rw [Nat.add_mod,Nat.mul_mod,ho,one_mul,Nat.mod_mod]
    omega
  have hb3 : b^2%3=1 := by
    have table : ∀ i : Fin 3, i.val≠0 → i.val^2%3=1 := by decide
    rw [Nat.pow_mod]
    exact table ⟨b%3,by omega⟩ (by change b%3≠0; omega)
  have hm : b*(a+d*b) ≡ a*b+d [MOD 9] := by
    obtain ⟨k,hk⟩ := hd
    have h : b^2 ≡ 1 [MOD 3] := hb3
    have h' := (h.mul_left' 3).mul_left k
    rw [hk,show b*(a+3*k*b)=a*b+k*(3*b^2) by ring,
      show a*b+3*k=a*b+k*(3*1) by ring]
    exact h'.add_left _
  change b*(a+d*b)%9 = (a*b+d)%9 at hm
  unfold Cycle at *
  omega

private theorem descend {d a b : ℕ} (hd : 3 ∣ d) (ho : d%2=1)
    (ha : 0 < a) (hab : a ≤ b) (h3 : a%3=b%3) (ha3 : ¬3 ∣ a)
    (he : b^2+d=a^2+d*a*b ∨ b^2=a^2+d*a*b+d) : Cycle d a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    have hd3 : 3 ≤ d := by omega
    by_cases h₁ : a=1
    · subst a
      rcases he with h|h
      · have hf : (b:ℤ)^2+d=1+d*b := by exact_mod_cast (by simpa using h : b^2+d=1+d*b)
        have hg : ((b:ℤ)-1)*(b+1-d)=0 := by linear_combination hf
        rcases mul_eq_zero.mp hg with hh|hh
        · unfold Cycle
          rw [show b=1 by omega]
          left; decide
        omega
      have hf : (b:ℤ)^2=1+d*b+d := by exact_mod_cast (by simpa using h : b^2=1+d*b+d)
      have hg : ((b:ℤ)+1)*(b-1-d)=0 := by linear_combination hf
      rcases mul_eq_zero.mp hg with hh|hh
      · omega
      unfold Cycle
      rw [one_mul]
      omega
    have hda : d*a ≤ b := by
      by_contra! he'
      have h₁ : d*a ≤ d*a*b-b^2+1 := by
        have ht := Nat.mul_le_mul_right (b-1) (show b+1 ≤ d*a by omega)
        rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,add_mul,one_mul] at ht
        have h₂ : b+1 ≤ (b+1)*b := Nat.le_mul_of_pos_right _ (by omega)
        rw [add_mul,one_mul] at h₂
        have h₃ : d*a ≤ d*a*b := Nat.le_mul_of_pos_right _ (by omega)
        rw [sq]
        omega
      have h₂ : d*2 ≤ d*a := Nat.mul_le_mul_left d (by omega)
      omega
    have hne : d*a ≠ b := by
      intro h
      have := dvd_mul_of_dvd_left hd a
      omega
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hda
    have hc0 : 0 < c := by omega
    have hca : c < a := by
      have h₁ : 3*a ≤ d*a := Nat.mul_le_mul_right _ hd3
      have h₂ : 2*d ≤ d*a := by rw [mul_comm]; exact Nat.mul_le_mul_left d (by omega)
      have h₃ : a^2+d < a*b := by
        have ht := Nat.mul_le_mul_left a (show d*a+1 ≤ b by omega)
        nlinarith only [ht,h₁,h₂,show 2 ≤ a by omega,Nat.mul_le_mul_left a h₁,
          Nat.mul_le_mul_right (d*a) (show 2 ≤ a by omega)]
      apply Nat.lt_of_mul_lt_mul_right
      have ht : c*b < a*b := by
        have hm : b^2=d*a*b+c*b := by rw [hc]; ring
        omega
      exact ht
    have hc3 : c%3 = a%3 := by
      have := dvd_mul_of_dvd_left hd a
      omega
    have he' : a^2+d=c^2+d*c*a ∨ a^2=c^2+d*c*a+d := by
      rcases he with h|h
      · right; rw [hc] at h; linear_combination h.symm
      left; rw [hc] at h; linear_combination h.symm
    have hi := ih c hca hc0 hca.le hc3 (by omega) he'
    rw [hc,add_comm]
    exact advance hd ho ha3 hi

theorem parity {d a b : ℕ} (hd : 3 ∣ d)
    (hab : a ≤ b) (h6 : a*b%6=1) (h9 : a*b%9≠1)
    (he : b^2+d=a^2+d*a*b ∨ b^2=a^2+d*a*b+d) : 2 ∣ d := by
  have table : ∀ i j : Fin 6, (i.val*j.val)%6=1 →
      i.val%2=1 ∧ j.val%2=1 ∧ i.val%3=j.val%3 ∧ i.val%3≠0 := by decide
  have h6' := h6
  rw [Nat.mul_mod] at h6'
  have ht : a%6%2=1 ∧ b%6%2=1 ∧ a%6%3=b%6%3 ∧ a%6%3≠0 :=
    table ⟨a%6,by omega⟩ ⟨b%6,by omega⟩ h6'
  by_contra ho
  have hc := descend hd (by omega) (by omega : 0<a) hab (by omega) (by omega) he
  unfold Cycle at hc
  omega

theorem ratio {Y t s : ℕ} (hx : Y+1=t*s) (ht : 2 < t) (hs : 2 < s)
    (h6 : 6 ∣ Y) (h9 : ¬9 ∣ Y)
    (hm : s^2 ≡ t^2+3*Y [MOD 9*Y]) :
    12*t < s ∨ 6*s < t := by
  rcases A211384ResidueDisparity.ratio hx ht hs hm with h|h
  · left
    have h₁ : t ≤ s := by omega
    have h₂ : t^2+3*Y ≤ s^2 := by
      have hs2 : t^2 ≤ s^2 := Nat.pow_le_pow_left h₁ 2
      have hy : 0 < Y := by nlinarith
      exact hm.symm.le_of_lt_add (by omega)
    have hne : s^2 ≠ t^2+3*Y := by
      intro he
      have he' : s^2+3=t^2+3*t*s := by
        rw [mul_assoc,← hx,mul_add,mul_one]
        omega
      have := parity (by decide : 3 ∣ 3) h₁ (by omega) (by omega) (Or.inl he')
      omega
    have h₃ : t^2+12*Y ≤ s^2 := by
      have hm' : t^2+12*Y ≡ s^2 [MOD 9*Y] := by
        rw [show t^2+12*Y=t^2+3*Y+9*Y by ring,Nat.add_modulus_modEq_iff]
        exact hm.symm
      exact hm'.le_of_lt_add (by omega)
    have ht4 : 4 ≤ t := by
      by_contra! he
      rw [show t=3 by omega] at hx
      omega
    by_contra! hn
    nlinarith only [h₃,hx,Nat.mul_le_mul_right s hn,show 12 < t^2 by nlinarith]
  exact Or.inr h

theorem gap {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) (h9 : ¬9 ∣ a (p-1)) :
    144*a (p^2) < (a p)^3 ∨ 36*(a p)^3 < a (p^2) := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨t,s,_,hx,ha,ht,hs,_⟩ := A211384ResidueQuartic.quartic hp hp5 hu hd h9
  have hxy := (OMA.A211384.prime_increment p hp3 hp).symm.trans hx
  obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  obtain ⟨h6,h216,_⟩ := A211384FreeResidue.forced hp hp5 hb
  have hb' : a (p-1) ∣ a (p^2-1) := by rw [hb]; exact dvd_mul_right ..
  have hm := A211384ResidueDisparity.identity hxy (hu.symm.trans ha) hb'
    ((by decide : 27 ∣ 216).trans h216) ((by decide : 3 ∣ 6).trans h6) h9
  rw [ha,hx]
  rcases ratio hxy ht hs h6 h9 hm with h|h
  · left
    have hlt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
      (show 0 < t^3*s by positivity)
    convert hlt using 1 <;> ring
  right
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    (show 0 < t^3*s by positivity)
  convert hlt using 1 <;> ring

end A211384ResiduePell
