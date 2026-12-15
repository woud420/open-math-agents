import A211384ScaleStrongDrop
import A211384ProngTwice

/-!
# Prime dilations at scales two and three
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

open A211384Global

variable {m d n N v : ℕ}

/-- Every prime drop at scale two or three with one odd prime is a
strong drop, regardless of the parity or factorization of the base. -/
def SmallDrop (N : ℕ) : Prop := ∃ p q z : ℕ,
    (p=2 ∨ p=3) ∧ q.Prime ∧ (p=3 ∨ q≠2) ∧ 1<z ∧ p*q*z<N ∧
    mult p (q*z) < mult p z

theorem to_strong (ha : SmallDrop N) : StrongPrimeDrop N := by
  obtain ⟨p,q,z,hp,hq,hneq,hz,hl,h⟩ := ha
  refine ⟨p,q,z,hp.elim (by rintro rfl;exact Nat.prime_two)
    (by rintro rfl;exact Nat.prime_three),hq,hz,hl,by omega,?_⟩
  rw [mul_assoc p q z,mult_eq p (q*z),mult_eq p z,mul_right_comm (mult p z)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h
    (pos _ (Nat.mul_pos hq.pos (by omega)))) (pos _ (by omega))

theorem small_mono (he : ¬SmallDrop N) (hm : m=2 ∨ m=3)
    (hd : 1<d) (hv : 0<v) (ho : m=3 ∨ ¬2∣v) (hl : m*(d*v)<N) :
    mult m d ≤ mult m (d*v) := by
  by_contra! h
  obtain ⟨p,r,hp,h₁,h₂⟩ := local_drop hv h
  have hr := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos h₁ hv)
  have h₃ : m*p*(d*r) ≤ m*(d*v) := by
    rw [show m*p*(d*r)=m*(d*(p*r)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv h₁))
  exact he ⟨m,p,d*r,hm,hp,ho.imp_right (fun h h' => h
    (h' ▸ ((dvd_mul_right p r).trans h₁))),
    hd.trans_le (Nat.le_mul_of_pos_right _ hr),h₃.trans_lt hl,by rwa [mul_comm p (d*r)]⟩

theorem small_triple (he : ¬SmallDrop N) (hn : 7≤n) (hl : 3*n<N) :
    12 ≤ mult 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have transfer (d : ℕ) (hd : d∣n) (h₀ : 7≤d) (h₁ : d<n) : 12 ≤ mult 3 n := by
      obtain ⟨v,hv⟩ := hd
      have h₂ := ih d h₁ h₀ (by omega)
      have h₃ := Nat.pos_of_mul_pos_left (show 0<d*v by omega)
      rw [hv] at hl ⊢
      exact h₂.trans (small_mono he (.inr rfl) (by omega) h₃ (.inl rfl) hl)
    by_cases hp : n.Prime
    · by_cases h : n=7
      · subst n; decide +kernel
      have ha := ih (n-1) (by omega) (by omega) (by omega)
      have hb := Nat.mul_le_mul_right (a (n-1)) ha
      rw [←mult_eq] at hb
      have hc := OMA.A211384.prime_increment n (by omega) hp
      have hd := increasing (show 3*(n-1)<3*n by omega)
      have hf := increasing.monotone (show 6≤n-1 by omega)
      have hh : a 6=12 := by decide +kernel
      by_contra! h₃
      have hg := Nat.mul_le_mul_right (a n) (show mult 3 n≤11 by omega)
      rw [←mult_eq] at hg
      omega
    obtain ⟨d,⟨v,hv⟩,h₀,h₁⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤n)).mp hp
    have h₂ := Nat.pos_of_mul_pos_left (show 0<d*v by omega)
    have h₃ : v<n := by rw [hv]; simpa using Nat.mul_lt_mul_of_pos_right h₀ h₂
    by_cases ha : 7≤d
    · exact transfer d ⟨v,hv⟩ ha h₁
    by_cases hb : 7≤v
    · exact transfer v ⟨d,by rw [mul_comm v d,hv]⟩ hb h₃
    by_cases hc : 2∣n
    · obtain ⟨r,hr⟩ := hc
      by_cases hh : 7≤r
      · exact transfer r ⟨2,by omega⟩ hh (by omega)
      rcases (show n=8 ∨ n=10 ∨ n=12 by omega) with h|h|h <;> rw [h] <;> decide +kernel
    have hm : n=9 ∨ n=15 ∨ n=25 := by
      interval_cases d <;> omega
    rcases hm with h|h|h <;> rw [h] <;> decide +kernel

end A211384Tri
#print axioms A211384Tri.to_strong
#print axioms A211384Tri.small_mono
#print axioms A211384Tri.small_triple
