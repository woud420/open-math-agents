import A211384DropSource

/-!
# A second cofactor must supply every odd prime power lost on doubling
-/
namespace A211384Drop
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem exchange {n d r s i : ℕ} (hn : 3≤n) (hv : mult 2 n=2)
    (hw : 2 < mult 2 (n-1)) (hd : d∣n) (hr : r.Prime) (hr' : 2<r)
    (hs : 0<s) (hs' : r^s∣mult 2 d) (hi : r^i∣a d) :
    ∃ p∈n.primeFactors, ¬n/p∣d ∧ ¬r∣mult 2 (n/p) ∧ r^(s+i)∣a (n/p) ∧
      r^s∣missing (a (n/p)) (a d) := by
  obtain ⟨p,hp,h₁,h₂⟩ := old hn hv hw hr hr'
  have ht := pos _ (Nat.pos_of_dvd_of_pos hd (by omega : 0<n))
  have hd' := Nat.mul_dvd_mul_left 2 hd
  have hl := term_dvd hd'
  rw [mult_eq 2 d] at hl
  let e := (a d).factorization r
  have he : r^e∣a d := (hr.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl
  have h₃ := h₂ (s+e) (by rw [pow_add];exact (Nat.mul_dvd_mul hs' he).trans hl)
  have h₄ : ¬n/p∣d := by
    intro h
    have := (hr.pow_dvd_iff_le_factorization ht.ne').mp (h₃.trans (term_dvd h))
    change s+e ≤ e at this
    omega
  refine ⟨p,hp,h₄,h₁,h₂ _ (by rw [pow_add];exact (Nat.mul_dvd_mul hs' hi).trans hl),?_⟩
  have hdv := (lift_iff (pos _ (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd
    (Nat.mem_primeFactors.mp hp).2.1) (by omega : 0<n))) (y:=a d)).mpr
    (dvd_refl (missing (a (n/p)) (a d)))
  have h₅ := h₃.trans hdv
  rw [pow_add,mul_comm (r^s)] at h₅
  have h₇ : r.Coprime (a d/r^e) := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have h₈ := Nat.mul_dvd_mul_left (r^e) h
    rw [Nat.mul_div_cancel' he,←pow_succ] at h₈
    have := (hr.pow_dvd_iff_le_factorization ht.ne').mp h₈
    unfold e at *
    omega
  apply (h₇.pow_left s).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hr.pos e)
  rwa [←mul_assoc,Nat.mul_div_cancel' he]

#print axioms exchange
end A211384Drop
