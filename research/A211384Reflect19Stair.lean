import A211384Reflect19Rows

/-!
# Prime counts between the two aligned endpoints

Suppose a row Q_c stays strictly between e a(c) and (e+1) a(c).
At each prime t in (p,q], offsets x and y immediately before
and at t obey x<y and a(c) divides xy. Successive products
are strictly increasing positive multiples of a(c).
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}


namespace Aligned
variable {e A B C X Y D : ℕ}

theorem pair_step (h : Aligned n p q l V) (hc : c≤l)
    (h₀ : e*a c < mult c p) (h₁ : mult c q < (e+1)*a c)
    (ht : p< i) (ht' : i≤q) (hj : i.Prime) :
    0 < mult c (i-1)-e*a c ∧ mult c (i-1)-e*a c < mult c i-e*a c ∧
    a c∣(mult c (i-1)-e*a c)*(mult c i-e*a c) ∧
    (∀ s k, Nat.Prime s → s^k∣a c →
      s^k∣mult c (i-1)-e*a c ∨ s^k∣mult c i-e*a c) := by
  have hi' := Nat.sub_le i 1
  have h₂ := h.monotone hc (Nat.sub_le p 1) (by omega : p≤ i-1) (by omega)
  have h₃ := h.monotone hc (by omega : p-1≤ i-1) hi' ht'
  have h₄ := h.monotone hc (by omega : p-1≤ i) ht' le_rfl
  have hi : 3≤ i := h.odd.trans ht.le
  have h₅ : mult c (i-1)< mult c i := by
    apply lt_of_le_of_ne h₃
    intro hh
    have h₆ := scale_constant_dvd hi hj hh
    have := Nat.le_of_dvd (by omega : 0< mult c i-e*a c)
      (Nat.dvd_sub h₆ (dvd_mul_left ..))
    rw [add_mul,one_mul] at h₁
    omega
  have h₆ (j : ℕ) : a c∣(mult c j-e*a c)*a j := by
    rw [Nat.sub_mul,←mult_eq]
    exact Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have h₇ : (a (i-1)).Coprime (a i) := by rw [OMA.A211384.prime_increment i hi hj];simp
  have h₈ := dvd_mul_of_dvd_left (h₆ (i-1)) (mult c i-e*a c)
  have h₉ := dvd_mul_of_dvd_left (h₆ i) (mult c (i-1)-e*a c)
  rw [mul_right_comm] at h₈
  rw [mul_right_comm,mul_comm (mult c i-e*a c)] at h₉
  have h₁₀ := Nat.dvd_gcd h₈ h₉
  rw [Nat.gcd_mul_left,h₇.gcd_eq_one,mul_one] at h₁₀
  refine ⟨by omega,by omega,h₁₀,?_⟩
  intro s k hs hd
  rcases em (s∣a (i-1)) with h'|h'
  · exact .inr (((h₇.of_dvd_left h').pow_left _).dvd_of_dvd_mul_right (hd.trans (h₆ i)))
  exact .inl (((hs.coprime_iff_not_dvd.mpr h').pow_left _).dvd_of_dvd_mul_right (hd.trans (h₆ _)))

theorem steps (h : Aligned n p q l V) (hc : c≤l)
    (h₀ : e*a c < mult c p) (h₁ : mult c q < (e+1)*a c)
    (f : Fin k ↪o ℕ) (hf : ∀ i, p<f i ∧ f i≤q ∧ (f i).Prime) :
    k*a c + (mult c q-e*a c) ≤ (mult c q-e*a c)^2 := by
  let x (i : Fin k) := mult c (f i-1)-e*a c
  let y (i : Fin k) := mult c (f i)-e*a c
  have pair (i : Fin k) : 0<x i ∧ x i<y i ∧ a c∣x i*y i := by
    obtain ⟨hp,hq,ht⟩ := hf i
    have h₂ := h.pair_step hc h₀ h₁ hp hq ht
    exact ⟨h₂.1,h₂.2.1,h₂.2.2.1⟩
  have chain (i j : Fin k) (hij : i<j) : y i≤x j := by
    have h₂ := f.strictMono hij
    have h₃ := (hf i).1
    have h₄ := (hf j).2.1
    exact Nat.sub_le_sub_right (h.monotone hc (by omega) (show f i≤f j-1 by omega)
      (by omega)) _
  have bound (i : Fin k) : (i.val+1)*a c≤x i*y i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      obtain ⟨hx,hy,hd⟩ := pair ⟨0,hi⟩
      simpa using Nat.le_of_dvd (Nat.mul_pos hx (hx.trans hy)) hd
    | succ i ih =>
      let u : Fin k := ⟨i,by omega⟩
      let v : Fin k := ⟨i+1,hi⟩
      obtain ⟨hx,hy,hd⟩ := pair u
      obtain ⟨hx',hy',hd'⟩ := pair v
      have h₂ := chain u v (by simp [u,v])
      have h₃ : x u*y u < x v*y v :=
        (Nat.mul_lt_mul_of_pos_right (hy.trans_le h₂) (hx.trans hy)).trans_le
          (Nat.mul_le_mul_left _ (h₂.trans hy'.le))
      have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub hd' hd)
      have h₅ : (i+1)*a c≤x u*y u := ih u.isLt
      change (i+1+1)*a c≤x v*y v
      rw [add_mul,one_mul];omega
  let w := mult c q-e*a c
  by_cases hk : 0<k
  · let i : Fin k := ⟨k-1,by omega⟩
    have h₂ := bound i
    rw [show i.val+1=k by unfold i;simp;omega] at h₂
    have h₃ : y i≤w :=
      Nat.sub_le_sub_right (h.monotone hc (by have := (hf i).1;omega) (hf i).2.1 le_rfl) _
    have h₄ : x i+1≤w := (pair i).2.1.trans_le h₃
    have h₅ := Nat.mul_le_mul h₄ (le_refl w)
    rw [add_mul,one_mul] at h₅
    rw [sq]
    exact (Nat.add_le_add_right (h₂.trans (Nat.mul_le_mul_left _ h₃)) _).trans h₅
  rw [show k=0 by omega,zero_mul,zero_add]
  exact Nat.le_self_pow (by decide) _

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.steps
