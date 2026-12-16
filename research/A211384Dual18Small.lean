import A211384Dual18Bound

/-!
# If no pair grows by five, every doubling quotient on the large deletions is three or four

One row maximizes the power of three in the original basis. Its
quotient must be a power of two. All other rows interact with it.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {d p q r x y u v t C K : ℕ} {S : Finset ℕ}

theorem Family.need_share (h : Family d t S) (hp : p∈S)
    (hr : r.Prime) (hk : 0<K) (hd : r^K∣need t (d/p)) :
    ∃ q∈S, p≠q ∧ r^K∣share t (d/p) (d/q) := by
  have hx := row_pos (h.sub hp)
  have h₀ := ((Nat.mul_dvd_mul_right hd (a (d/p))).trans (h.row hp))
  have h₁ := (Nat.factorization_le_iff_dvd
    (Nat.mul_pos (pow_pos hr.pos K) (pos _ hx)).ne' (basis_pos h.sub).ne').mpr h₀ r
  rw [Nat.factorization_mul (pow_pos hr.pos K).ne' (pos _ hx).ne',Finsupp.add_apply,
    Nat.factorization_pow_self hr,val_basis h.sub] at h₁
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup S h.inhabited
    (fun i => (a (d/i)).factorization r)
  rw [he] at h₁
  have hy := row_pos (h.sub hq)
  refine ⟨q,hq,?_,Nat.dvd_gcd hd ((hr.pow_dvd_iff_le_factorization
    (missing_pos _ (pos _ hy)).ne').mpr ?_)⟩
  · intro hh
    subst q
    omega
  rw [val_missing (pos _ hy) (pos _ hx)]
  omega

theorem Family.small_need (h : Family d t S) (hs : Small d 5 S) (hp : p∈S) :
    need t (d/p)∣12 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r k hr hd
  by_cases hk : k=0
  · simp [hk]
  obtain ⟨q,hq,hne,h₀⟩ := h.need_share hp hr (by omega) hd
  have hx := row_pos (h.sub hp)
  have h₁ := h₀.trans (share_dvd hx t (d/q))
  have h₂ := (Nat.le_of_dvd (gain_pos hx _) h₁).trans_lt (hs _ hp _ hq hne)
  have h₃ := pow_pos hr.pos k
  interval_cases r^k <;> decide

theorem Family.small_quot (h : Family d 4 S) (hs : Small d 5 S) (hp : p∈S) :
    mult 2 (d/p)∣48 := by
  have h₀ : (mult 2 (d/p)).gcd 4 * need 4 (d/p) = mult 2 (d/p) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [←h₀]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (h.small_need hs hp)

theorem common_divides (x y : ℕ) (hx : 0<x)
    (hu : u ∣ mult 2 x) (hv : u ∣ mult 2 y) : u∣gain x y := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left (a y) (pos _ hx))
  rw [gain_eq,mul_comm,mult_eq 2 x,mult_eq 2 y]
  exact Nat.dvd_gcd (Nat.mul_dvd_mul hu (Nat.gcd_dvd_left ..))
    (Nat.mul_dvd_mul hv (Nat.gcd_dvd_right ..))

theorem Family.minimalFour (h : Family d 4 S) (hs : Small d 5 S)
    (hl : S ⊆ largeRows d) (hu : ∀ p∈S, 3≤ mult 2 (d/p)) :
    ∃ q∈S, mult 2 (d/q)=4 := by
  by_contra! hh
  obtain ⟨T,ht,hf⟩ := h.minimal
  have ho : Obstruction d 4 3 T := by
    have hneed (p : ℕ) (hp : p∈T) : 1 < need 4 (d/p) := by
      have h₁ := hu p (ht hp)
      have h₂ := hh p (ht hp)
      by_cases hx : 4 < mult 2 (d/p)
      · exact need_large (by decide) hx
      rw [need,show mult 2 (d/p)=3 by omega]
      decide
    exact ⟨hf,ht.trans hl,fun p hp => hu _ (ht hp),hneed,
      hf.cycle (by decide) (hf.toFamily.nontrivial hneed)⟩
  obtain ⟨p,hp,q,hq,hpq,h₀⟩ := ho.large_pair (by decide)
  exact h₀.not_gt (hs _ (ht hp) _ (ht hq) hpq)

end A211384Dual18
