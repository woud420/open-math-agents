import A211384Offset19CRT

/-!
# Sharing a residue test across several cofactors

Factor a(n)=dP and suppose the selected terms a(i) satisfy P=X(i)a(i).
A divisor W of the preceding term and the residue of d modulo W
give a common congruence for P. The greedy ceiling at one index can
then force a unit jump at a different index.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


variable {P L W K r t : ℕ}

/-- The tests use d only modulo W. No coprimality assumption is needed. -/
theorem spacing (h : Bad n) (hd : d*P=a n)
    (hw : W∣a (n-1)) (hr : d ≡ r [MOD W]) (hl : L∣P)
    (hk : L∣K) (ht : r*K ≡ w [MOD W]) :
    K ≡ w*P [MOD L*W] := by
  have hc : (d*P).Coprime W := by
    rw [hd,h.2.2.2.2]
    exact (show (a (n-1)+1).Coprime (a (n-1)) by simp).of_dvd_right hw
  have h₁ : L.Coprime W := hc.of_dvd_left (dvd_mul_of_dvd_right hl _)
  have h₂ : W.Coprime d := (hc.of_dvd_left (dvd_mul_right ..)).symm
  have h₃ : K ≡ w*P [MOD W] := by
    apply Nat.ModEq.cancel_left_of_coprime h₂.gcd_eq_one
    apply Nat.ModEq.trans ((hr.mul_right K).trans ht)
    rw [mul_left_comm d w,hd,h.2.2.2.2]
    simpa using ((hw.modEq_zero_nat.add_right 1).mul_left w).symm
  have h₄ := dvd_mul_of_dvd_right hl w
  rcases le_total K (w*P) with he|he
  · exact (Nat.modEq_iff_dvd' he).mpr (h₁.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub h₄ hk) ((Nat.modEq_iff_dvd' he).mp h₃))
  exact ((Nat.modEq_iff_dvd' he).mpr (h₁.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hk h₄) ((Nat.modEq_iff_dvd' he).mp h₃.symm))).symm

/-- The same K determines every cofactor as soon as one upper
bound and one lower bound fit between the adjacent representatives. -/
theorem two_sided (h : Bad n) (hd : d*P=a n)
    (hw : W∣a (n-1)) (hr : d ≡ r [MOD W]) (hl : L∣P)
    (hk : L∣K) (ht : r*K ≡ w [MOD W])
    (hu : P=x*a u) (hv : P=y*a v) (hu' : 3≤u)
    (hlo : K<w*(y*(a (v-1)+1))+L*W)
    (hhi : w*(x*(a (u-1)+M u))<K+L*W) :
    w*P=K ∧ ∀ i z, P=z*a i → w*(z*a i)=K := by
  have h₀ := greedy _ hu'
  have h₁ : w*P≤w*(x*(a (u-1)+M u)) := by
    rw [hu]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h₂ : 0<v := by
    by_contra! he
    have hn := pos n (show 0<n by have := h.1;omega)
    rw [←hd,hv,show v=0 by omega] at hn
    have h₃ : a 0=0 := by decide +kernel
    simp [h₃] at hn
  have h₃ : w*(y*(a (v-1)+1))≤w*P := by
    rw [hv]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (increasing (show v-1<v by omega)))
  have he := band_eq (spacing h hd hw hr hl hk ht).symm
    ⟨h₁.trans_lt hhi,hlo.trans_le (Nat.add_le_add_right h₃ _)⟩
  exact ⟨he,fun _ _ ha => by rw [←ha,he]⟩

/-- The first possible residue at or above the non-unit threshold
must also lie below all the other greedy ceilings. -/
theorem transfer (h : Bad n) (hd : d*P=a n)
    (hw : W∣a (n-1)) (hr : d ≡ r [MOD W]) (hl : L∣P)
    (hk : L∣K) (ht : r*K ≡ w [MOD W])
    (hu : P=x*a u) (hv : P=y*a v) (hu' : 3≤u)
    (hv' : 26≤v) (hn : v<n) (hc : ¬v.Prime)
    (hlo : K<w*(y*(a (v-1)+2))+L*W)
    (hhi : w*(x*(a (u-1)+M u))<K) :
    Bad v ∧ Earlier n := by
  have h₀ := greedy _ hu'
  have h₁ : w*P<K := by
    apply lt_of_le_of_lt _ hhi
    rw [hu]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
    ((Nat.modEq_iff_dvd' h₁.le).mp (spacing h hd hw hr hl hk ht).symm)
  have hs := increasing (show v-1<v by omega)
  have hj : a v=a (v-1)+1 := by
    by_contra! hh
    have h₂ : w*(y*(a (v-1)+2))≤w*P := by
      rw [hv]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hb : Bad v := ⟨by omega,hc,by omega,by omega,hj⟩
  exact ⟨hb,v,hn,hb⟩

/-- Every selection can supply divisibility for the same comparison.
The values Z(i) can be proper-divisor terms or any known factors. -/
theorem family_dvd (S : Finset ℕ) (X Z : ℕ → ℕ)
    (he : ∀ i ∈ S, P=X i*a i) (hz : ∀ i ∈ S, Z i∣a i) :
    S.lcm (fun i => X i*Z i) ∣ P := by
  refine Finset.lcm_dvd ?_
  intro i hi
  rw [he i hi]
  exact Nat.mul_dvd_mul_left _ (hz i hi)

theorem family_transfer (h : Bad n) (hd : d*P=a n)
    (hw : W∣a (n-1)) (hr : d ≡ r [MOD W])
    (S : Finset ℕ) (X Z : ℕ → ℕ)
    (he : ∀ i ∈ S, P=X i*a i) (hz : ∀ i ∈ S, Z i∣a i)
    (hk : S.lcm (fun i => X i*Z i)∣K) (ht : r*K ≡ w [MOD W])
    (hu : u ∈ S) (hu' : 3≤u) (hhi : w*(X u*(a (u-1)+M u))<K) :
    ∀ v ∈ S, 26≤v → v<n → ¬v.Prime →
      K<w*(X v*(a (v-1)+2))+S.lcm (fun i => X i*Z i)*W → Bad v ∧ Earlier n := by
  intro v hv hv' hn hc hlo
  exact transfer h hd hw hr (family_dvd S X Z he hz) hk ht (he u hu) (he v hv)
    hu' hv' hn hc hlo hhi

end A211384Offset19
#print axioms A211384Offset19.spacing
#print axioms A211384Offset19.two_sided
#print axioms A211384Offset19.transfer
#print axioms A211384Offset19.family_dvd
#print axioms A211384Offset19.family_transfer
