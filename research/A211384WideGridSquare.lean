import A211384WideGrid

/-!
# Samples from short square windows and exact arcs

Every d≤p−1 gives a short-window sample from the term at
⌊(p²−1)/d⌋. In the exact arc the same construction applies
to every d≤j=(p−1)/2 when Q≥2, and to even d for all Q.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384BoxUpper
set_option maxHeartbeats 1900000

theorem grid_quotient {M w D W Q c : ℕ} (hd : 0<D) (hd' : D≤w+1)
    (hc : c∣D) (hw : W<Q*a (c*(M/D))) :
    Sample Q M w W (c*(M/D)) ∧ M%(c*(M/D))≤M%D := by
  have h₀ := Nat.mod_add_div M D
  have h₁ := Nat.mod_lt M hd
  have h₂ : c*(M/D)∣M-M%D := by
    rw [show M-M%D=D*(M/D) by omega]
    exact mul_dvd_mul hc dvd_rfl
  have h₃ : M ≡ M%D [MOD c*(M/D)] :=
    ((Nat.modEq_iff_dvd' (by omega)).mpr h₂).symm
  change M%(c*(M/D))=M%D%(c*(M/D)) at h₃
  have h₄ := Nat.mod_le (M%D) (c*(M/D))
  exact ⟨⟨by omega,hw⟩,by omega⟩

theorem grid_short {p : ℕ} (hp : 2≤p) (hw : window p=a p) :
    Grid (a (p^2)) 1 (p^2-1) (p-1) (a p) ∧
    ∀ D : ℕ, 0<D → D≤p-1 → let t:=(p^2-1)/D
      Sample 1 (p^2-1) (p-1) (a p) t ∧ (p^2-1)%t=(p^2-1)%D := by
  have hp₀ : 0<p^2 := by positivity
  have h₀ : p*(p-1)+(p-1)=p^2-1 := by
    have h₁ : 1≤p := by omega
    have h₂ : p≤p*p := Nat.le_mul_of_pos_left p (by omega)
    rw [Nat.mul_sub,mul_one,sq]
    omega
  constructor
  · refine ⟨by decide,fun n hn hn' => ?_⟩
    have h₁ := SuperGrowth.increasing.monotone (show p*(p-1)≤n by omega)
    have h₂ := SuperGrowth.increasing (show n<p^2 by omega)
    unfold window at hw
    rw [one_mul]
    omega
  intro D hd hd' t
  have ht : p+1≤t := (Nat.le_div_iff_mul_le hd).mpr (by
    have h₁ := Nat.mul_le_mul_left (p+1) hd'
    rw [add_mul p 1 (p-1),one_mul,h₀] at h₁
    exact h₁)
  have h₂ : 1*((p^2-1)/D)=t := by rw [one_mul]
  have h₃ := (grid_quotient (M:=p^2-1) (Q:=1) (W:=a p) (w:=p-1)
    hd (by omega) (one_dvd _) (by rw [h₂,one_mul];exact SuperGrowth.increasing ht)).1
  rw [h₂] at h₃
  have h₄ := Nat.mod_add_div (p^2-1) D
  have h₅ := Nat.mod_lt (p^2-1) hd
  have h₆ : t∣(p^2-1)-(p^2-1)%D := by
    rw [show p^2-1-(p^2-1)%D=D*((p^2-1)/D) by omega]
    exact dvd_mul_left ..
  have h₇ : (p^2-1)%D ≡ p^2-1 [MOD t] := (Nat.modEq_iff_dvd' (by omega)).mpr h₆
  unfold Nat.ModEq at h₇
  rw [Nat.mod_eq_of_lt (show (p^2-1)%D<t by omega)] at h₇
  exact ⟨h₃,h₇.symm⟩

theorem grid_arc {p j e Q : ℕ} (hp : 3≤p) (hj : p-1=2*j)
    (hQ : 0<Q) (h : Arc p j e Q) :
    Grid (2*a p^e) Q (p*j+j) j (2*a p) ∧
    ∀ D c : ℕ, 0<D → D≤j → c∣D → 2≤Q*c → let t:=c*((p*j+j)/D)
      Sample Q (p*j+j) j (2*a p) t ∧ (p*j+j)%t=(p*j+j)%D := by
  constructor
  · refine ⟨hQ,fun n hn hn' => ?_⟩
    obtain ⟨E,hE,hE',h₁,_⟩ := h n (by omega) hn'
    omega
  intro D c hd hd' hc hqc t
  have h₀ : 0<c := Nat.pos_of_mul_pos_left (by omega : 0<Q*c)
  have h₁ : p+1≤(p*j+j)/D := (Nat.le_div_iff_mul_le hd).mpr (by
    have h₂ := Nat.mul_le_mul_left (p+1) hd'
    rw [add_mul p 1 j,one_mul] at h₂
    exact h₂)
  have h₂ : p+1≤t := h₁.trans (Nat.le_mul_of_pos_left _ h₀)
  have h₃ : c*a ((p*j+j)/D)≤a t := by
    have h₃' : 0<(p*j+j)/D := by omega
    have h₄ : (p*j+j)/D ∣ 0 := dvd_zero _
    have h₅ := (multiple_spacing h₃' (Nat.zero_le t) h₄ (dvd_mul_left ..)).2
    rw [show a 0=0 by decide,Nat.sub_zero,Nat.sub_zero] at h₅
    unfold t at *
    rw [mul_comm c ((p*j+j)/D),mul_left_comm,mul_comm _ c] at h₅
    rw [mul_comm c ((p*j+j)/D)] at ⊢
    exact Nat.le_of_mul_le_mul_left h₅ h₃'
  have h₄ : 2*a p<Q*a t := calc
    _ < 2*a ((p*j+j)/D) := Nat.mul_lt_mul_of_pos_left (SuperGrowth.increasing h₁) (by decide)
    _ ≤ Q*c*a ((p*j+j)/D) := Nat.mul_le_mul_right _ hqc
    _ ≤ Q*a t := by rw [mul_assoc];exact Nat.mul_le_mul_left _ h₃
  have h₅ := (grid_quotient (M:=p*j+j) (w:=j) hd (by omega) hc h₄).1
  have h₆ := Nat.mod_add_div (p*j+j) D
  have h₇ := Nat.mod_lt (p*j+j) hd
  have h₈ : t∣(p*j+j)-(p*j+j)%D := by
    rw [show p*j+j-(p*j+j)%D=D*((p*j+j)/D) by omega]
    exact mul_dvd_mul hc dvd_rfl
  have h₉ : (p*j+j)%D ≡ p*j+j [MOD t] := (Nat.modEq_iff_dvd' (by omega)).mpr h₈
  unfold Nat.ModEq at h₉
  rw [Nat.mod_eq_of_lt (show (p*j+j)%D<t by omega)] at h₉
  exact ⟨h₅,h₉.symm⟩

#print axioms grid_short
#print axioms grid_arc
end A211384Wide
