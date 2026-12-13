import A211384SixthSchmidt

/-!
# Unconditional simultaneous bounds on the eight forms

Fix Q ≥ 2 and let the multiplier H vary from Q^5000 to Q^5005.
Uniform bounds on the eight rows have product at most Q^(−51).
-/

namespace A211384Sixth
open Finset Matrix
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 30000

noncomputable def rowBound (Q : ℝ) (i : Fin 8) : ℝ :=
  if i.val=7 then 1/Q^4944 else Q^15696/Q^(4999*i.val)

theorem row_nonneg {Q : ℝ} (hq : 0<Q) (i : Fin 8) : 0≤rowBound Q i := by
  unfold rowBound
  split <;> positivity

theorem row_product {Q : ℝ} (hq : 0<Q) :
    (∏ i : Fin 8, rowBound Q i)=1/Q^51 := by
  rw [Fin.prod_univ_eight]
  simp only [rowBound]
  norm_num
  field_simp

private theorem upper_pow {n k m : ℕ} (hk : 0<k) (hq : 0<n)
    (x : ℕ) (h : x^k ≤ n^m) (d : ℕ) (hd : m≤d*k) :
    x≤n^d := by
  apply (Nat.pow_left_strictMono hk.ne').le_iff_le.mp
  rw [←pow_mul]
  exact h.trans (Nat.pow_le_pow_right hq hd)

private theorem scales {Q A B H X D L c f : ℕ} (hq : 2≤Q)
    (ha : 0<A) (hb : 0<B) (hu : H≤Q^5005)
    (p : Critical A B H X D L c f) :
    D≤Q^51 ∧ A*c^6 ≤ Q^15693 ∧ c≤Q^2616 ∧ f≤Q^2616 := by
  have hq₀ : 0<Q := by omega
  have hd := upper_pow (by decide) hq₀ D (p.hD.trans hu) 51 (by decide)
  have hx : X≤Q^15641 := by
    have h := (p.hX.trans (Nat.pow_le_pow_left hu 100))
    rw [←pow_mul] at h
    exact upper_pow (by decide) hq₀ X h 15641 (by decide)
  have he : A*c^6 ≤ Q^15693 := by
    calc
      _ ≤ 2*D*X := p.he
      _ ≤ Q*Q^51*Q^15641 := Nat.mul_le_mul (Nat.mul_le_mul hq hd) hx
      _ = _ := by rw [←pow_succ',←pow_add]
  exact ⟨hd,he,
    upper_pow (by decide) hq₀ c ((Nat.le_mul_of_pos_left _ ha).trans he) 2616 (by decide),
    upper_pow (by decide) hq₀ f ((Nat.le_mul_of_pos_left _ hb).trans (p.h₃.trans he)) 2616
      (by decide)⟩

private theorem last_bound {Q D E H : ℝ}
    (hq : 2≤Q) (hd₀ : 0≤D) (he₀ : 0≤E) (hd : D≤Q^51) (he : E≤Q^15693) (hl : Q^5000≤H) :
    16*D/H+22000*E*(2/H)^8 ≤ 1/Q^4944 := by
  have hp : 0<Q := by linarith
  have hh : 0<H := (pow_pos hp 5000).trans_le hl
  have h₁ : 16*D/H ≤ 1/(2*Q^4944) := by
    apply (div_le_div_iff₀ hh (by positivity)).mpr
    rw [one_mul]
    calc
      _ = 32*D*Q^4944 := by ring
      _ ≤ Q^5*Q^51*Q^4944 := by
        have h₂ : 32 ≤ Q^5 := by
          exact (by norm_num : (32:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) hq _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h₂ hd hd₀ (pow_nonneg hp.le _)) (pow_nonneg hp.le _)
      _ = Q^5000 := by rw [←pow_add,←pow_add]
      _ ≤ H := hl
  have h₂ : 22000*E*(2/H)^8 ≤ 1/(2*Q^4944) := by
    rw [div_pow,←mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos hh _) (by positivity)).mpr
    rw [one_mul]
    calc
      _ = 11264000*E*Q^4944 := by ring
      _ ≤ Q^24*Q^15693*Q^4944 := by
        have h₃ : 11264000 ≤ Q^24 :=
          (by norm_num : (11264000:ℝ)≤2^24).trans (pow_le_pow_left₀ (by norm_num) hq _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h₃ he he₀ (pow_nonneg hp.le _))
          (pow_nonneg hp.le _)
      _ ≤ (Q^5000)^8 := by
        rw [←pow_add,←pow_add,←pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hp.le _) hl _
  apply (add_le_add h₁ h₂).trans
  field_simp
  norm_num


private theorem monomial_bound {Q x c f H : ℝ}
    (hq : 2≤Q) (hx : 0≤x) (hc : c ≤ Q^2616)
    (hf : 0≤f) (hf' : f ≤ Q^2616) (hh : Q^5000≤H) (h : H*x≤2*c)
    (i : Fin 7) :
    |x^i.val*f^(6-i.val)| ≤ rowBound Q i.castSucc := by
  have hp : 0<Q := by linarith
  have h₁ : x≤Q^2616/Q^4999 := by
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    apply le_of_mul_le_mul_left _ hp
    rw [←mul_assoc,mul_comm Q x,mul_assoc,←pow_succ',mul_comm x]
    exact (mul_le_mul_of_nonneg_right hh hx).trans (h.trans
      ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hq (pow_nonneg hp.le _))))
  rw [abs_of_nonneg (by positivity)]
  have hi : i.castSucc.val≠7 := by simp;omega
  unfold rowBound
  rw [if_neg hi,Fin.val_castSucc]
  calc
    _ ≤ (Q^2616/Q^4999)^i.val*(Q^2616)^(6-i.val) := by gcongr
    _ = _ := by
      rw [div_pow,div_mul_eq_mul_div,←pow_add,Nat.add_sub_of_le (by omega),
        ←pow_mul,←pow_mul]

theorem rows {A B Q H X D L c f : ℕ} {α : ℝ}
    (ha : 0<A) (hb : 0<B) (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (hq : 2≤Q) (hl : Q^5000≤H) (hu : H≤Q^5005)
    (p : Critical A B H X D L c f) (i : Fin 8) :
    |∑ j : Fin 8, forms A α i j*(coordinates c f L j:ℝ)| ≤ rowBound Q i := by
  have hp : 0<H := (pow_pos (show 0<Q by omega) 5000).trans_le hl
  obtain ⟨hd,he,hc,hf⟩ := scales hq ha hb hu p
  obtain ⟨h₁,h₂,h₃⟩ := taylor ha hp p.hc hα hα' p.h₁ p.h₂ p.h₃
  have hq₀ : (2:ℝ) ≤ Q := by exact_mod_cast hq
  have hl₀ : (Q:ℝ)^5000≤H := by exact_mod_cast hl
  induction i using Fin.lastCases with
  | last =>
    have hr : (∑ j : Fin 8, forms A α (Fin.last 7) j * (coordinates c f L j : ℝ)) =
        4*(L:ℝ)-A*poly ((c:ℝ)-α*f) (α*f) := by
      have hcoeff : ∀ j : Fin 7, forms A α (Fin.last 7) j.castSucc =
          -(A:ℝ)*((![521,-3240,8343,-11248,8343,-3240,521] : Fin 7 → ℤ) j)*α^(6-j.val) := by
        intro j
        fin_cases j <;> rfl
      rw [Fin.sum_univ_castSucc]
      simp_rw [hcoeff]
      norm_num [Fin.sum_univ_seven,coordinates,forms,poly,
        show (![521,-3240,8343,-11248,8343,-3240,521] : Fin 7 → ℤ) 2 = 8343 by rfl,
        show (![521,-3240,8343,-11248,8343,-3240,521] : Fin 7 → ℤ) 3 = -11248 by rfl,
        show (![521,-3240,8343,-11248,8343,-3240,521] : Fin 7 → ℤ) 4 = 8343 by rfl,
        show (![521,-3240,8343,-11248,8343,-3240,521] : Fin 7 → ℤ) 5 = -3240 by rfl,
        show (![521,-3240,8343,-11248,8343,-3240,521] : Fin 7 → ℤ) 6 = 521 by rfl]
      ring
    rw [hr]
    exact h₃.trans (last_bound hq₀ (by positivity) (by positivity)
      (by exact_mod_cast hd) (by exact_mod_cast he) hl₀)
  | cast i =>
    have hr : (∑ j : Fin 8, forms A α i.castSucc j * (coordinates c f L j : ℝ)) =
        ((c:ℝ)-α*f)^i.val*f^(6-i.val) := by
      fin_cases i <;> norm_num [Fin.sum_univ_eight,forms,coordinates,Nat.choose] <;> ring
    rw [hr]
    exact monomial_bound hq₀ h₁ (by exact_mod_cast hc) (by positivity)
      (by exact_mod_cast hf) hl₀ h₂ i

end A211384Sixth
