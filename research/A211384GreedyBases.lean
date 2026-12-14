import A211384GreedyBoundary

/-!
# Pure prime powers with odd base below 179
-/
namespace A211384GreedyTable
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxHeartbeats 4000000

def depth (p : ℕ) := if p≤37 then 4 else if p≤131 then 3 else 2

def base_check (f : ℕ → ℕ) (p : ℕ) : Bool :=
  p<3 || !prime p || p==47 || p==59 || p==83 || p==107 ||
  (p^depth p≤2500000 && (f (p^depth p)).gcd (f (p-1)) != 1)

theorem bases {f : ℕ → ℕ} (hf : ∀ n, 0<n → n≤2500000 → f n=a n)
    (hb : ∀ p : Fin 179, base_check f p.val=true) (hw : 6∣a (47^4))
    (hu : ∀ n≤5000000, ¬Bad n)
    {p k : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hp₁ : p<179)
    (hc : Bad (p^k)) : p=59 ∨ p=83 ∨ p=107 := by
  have h₀ : 5000000<p^k := by by_contra! h;exact hu _ h hc
  have h₁ : p-1∣p^k-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one p (show 1∣k by simp)
  have h₂ : p≠47 := by
    rintro rfl
    have h₃ : 4≤k := by
      by_contra! h
      have h₄ := Nat.pow_le_pow_right (by decide : 0<47) (show k≤3 by omega)
      norm_num at h₄
      omega
    exact exclude47 hw (pow_dvd_pow _ h₃) h₁ hc
  have h₃ : base_check f p=true := hb ⟨p,hp₁⟩
  have h₄ := (prime_iff (by omega)).mpr hp
  simp only [base_check,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq,
    Bool.and_eq_true,bne_iff_ne,h₄] at h₃
  by_contra! hn
  have h₅ : p^depth p≤2500000 ∧ (f (p^depth p)).gcd (f (p-1))≠1 := by
    simp [show ¬p<3 by omega,h₂,hn.1,hn.2.1,hn.2.2] at h₃
    exact h₃
  have h₆ : depth p≤k := by
    by_contra! h
    have := Nat.pow_le_pow_right hp.pos h.le
    omega
  have h₇ : (a (p^k)).Coprime (a (p^k-1)) := by rw [hc.2.2.2.2];simp
  have h₈ := (h₇.of_dvd_left (term_dvd (pow_dvd_pow p h₆))).of_dvd_right (term_dvd h₁)
  apply h₅.2
  rw [hf _ (by positivity) h₅.1,hf _ (by omega) (by omega)]
  exact h₈.gcd_eq_one

theorem odd_iff (hw : ∀ (p k : ℕ), p.Prime → 3≤p → p<179 →
    Bad (p^k) → p=59 ∨ p=83 ∨ p=107)
    {p k : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hp₁ : p<59) (hk : 2≤k) :
    a (p^k)=a (p^k-1)+1 ↔ p=5 ∧ k=2 := by
  constructor
  · intro h
    have h₀ : p∣p^k := dvd_pow_self _ (by omega)
    have h₁ : p<p^k := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1<k by omega)
    have h₂ : ¬(p^k).Prime := fun h' => ((Nat.dvd_prime h').mp h₀).elim (by omega) (by omega)
    have h₃ : p^k≠10 := by
      intro he
      rw [he] at h₀
      have : p=5 := by
        have h' := hp.dvd_mul.mp (show p∣2*5 from h₀)
        rcases h' with h'|h'
        · have := Nat.le_of_dvd (by decide) h';omega
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h'
      have h₄ := Nat.pow_le_pow_right hp.pos hk
      rw [this] at h₄ he
      omega
    have h₄ : p^k=25 := by
      by_contra hn
      have := hw p k hp hp₀ (by omega) ⟨by omega,h₂,h₃,hn,h⟩
      omega
    rw [h₄] at h₀
    have h₅ := hp.dvd_mul.mp (show p∣5*5 from h₀)
    have h₆ := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (h₅.elim id id)
    subst p
    exact ⟨rfl,(Nat.pow_right_injective (by decide : 1<5)) (show 5^k=5^2 from h₄)⟩
  rintro ⟨rfl,rfl⟩
  decide +kernel

#print axioms bases
#print axioms odd_iff
end A211384GreedyTable
