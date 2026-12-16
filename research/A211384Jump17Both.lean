import A211384Jump17Count

/-!
# Simultaneous threshold crossings on distinct prime dilations
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

def Joint (d : ℕ) : Prop :=
  ∃ p q : ℕ, p ∈ d.primeFactors ∧ q ∈ d.primeFactors ∧ p≠q ∧
    12000≤d/p ∧ 12000≤d/q

def EitherCross (N : ℕ) : Prop :=
  (∃ d, 2500000<d ∧ d<N ∧ Failure 2 12000 (2^36) d ∧ Joint d) ∨
  (∃ d, 1664100<d ∧ 2*d<N ∧ Failure 3 60000 (2^148) d ∧ Witness 3 60000 (2^148) d)

theorem three_first (hn : 60000≤n) (hl : 2*n<N) (hu : mult 3 n<2^148) : EitherCross N := by
  obtain ⟨d,hd,hf⟩ := failure (H:=60000) (C:=2^148) (k:=3) hn hu
  have hd₀ : 1664100<d := lt_of_not_ge fun hh => hf.low.not_ge (triple_floor (d:=d) hf.start hh)
  refine .inr ⟨d,hd₀,by omega,hf,?_⟩
  by_contra hw
  have ha : ∀ p ∈ d.primeFactors, d/p<60000 := by
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hy
    exact hw (hf.exposed hpr (.inl rfl) hy (Nat.mul_div_cancel' hpd).symm (by omega))
  exact (hf.step (by decide) (by omega) (by omega)).not_ge (no_all_small hd₀ ha)

private theorem cap_p (hd : 0<d) (hu : p*d<12000) :
    mult p d≤2^110 := by
  have h := (increasing.monotone hu.le).trans small_bound
  rw [mult_eq] at h
  exact (Nat.le_mul_of_pos_right _ (pos _ hd)).trans h

set_option maxHeartbeats 20000000 in
private theorem one_large_low (hn : 2500000<n) (hl : n<N) (hp : p.Prime) (h : n=p*z)
    (ha : ∀ q ∈ n.primeFactors, q≠p → n/q<12000)
    (hf : Failure 2 12000 (2^36) n) :
    EitherCross N := by
  have hz := Nat.pos_of_mul_pos_left (show 0<p*z by omega)
  have hs : a n<2^36*M n := hf.step (by decide) (by omega) (by omega)
  have hu := one_large hn hp h ha (B:=2^110) (by decide) (fun _ => cap_p)
  have hz' : 60000<z := by
    by_contra! h'
    have h₁ := Nat.mul_le_mul_left ((2^110)^2) (increasing.monotone h')
    have h₂ := increasing (show 1664100<n by omega)
    have h₄ : 2^36*((2^110)^2*a 60000) ≤ a 1664100 := by
      rw [←table_eq 60000 (by decide) (by decide),
        ←table_eq 1664100 (by decide) (by decide)]
      decide +kernel
    omega
  by_cases hp₂ : p=2
  · subst p
    have h₁ := one_large hn Nat.prime_two h ha (B:=2^28) (by decide) (fun _ hd hu => high_cap hd (by omega))
    have h₂ := increasing (show 3*z<2*n by omega)
    have h₃ := Nat.mul_le_mul_right (a n) hf.low
    rw [mult_eq 3] at h₂
    rw [Nat.succ_mul,←mult_eq] at h₃
    apply three_first (n:=z) (by omega) (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a:=a z)
    omega
  have hp₀ : 3≤p := by have := hp.two_le;omega
  have hp₁ := Nat.mul_le_mul_right z hp₀
  by_contra he
  have h₁ : ∀ t, 60000≤t → 2*t<N → 2^148*a t ≤ a (3*t) := by
    intro t ht htt
    have h₁ : 2^148≤ mult 3 t := le_of_not_gt (fun hv => he (three_first ht htt hv))
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (mult_eq ..).symm
  have h₂ := h₁ z hz'.le (by omega)
  by_cases hp' : 9≤p
  · have h₃ := Nat.mul_le_mul_right z hp'
    have h₄ := increasing.monotone (show 3*(3*z)≤n by omega)
    have h₅ := h₁ (3*z) (by omega) (by omega)
    omega
  have h₃ := increasing.monotone (show 3*z≤n by omega)
  have h₄ : p=3 ∨ p=5 ∨ p=7 := by
    have := hp.eq_two_or_odd
    omega
  rcases h₄ with rfl|rfl|rfl
  · have := one_large hn hp h ha (B:=2^55) (by decide) (fun _ => three_cap)
    omega
  · have := one_large hn hp h ha (B:=2^55) (by decide) (fun _ => five_cap)
    omega
  have h₄ := one_large hn hp h ha (B:=2^63) (by decide) (fun _ => seven_cap)
  have h₅ := Nat.mul_le_mul_right (a (3*z)) (hf.prior (3*z) (by omega) (by omega))
  rw [←mult_eq] at h₅
  have h₆ := increasing (show 2*(3*z)<n by omega)
  omega

theorem two_first (hn : 12000≤n) (hl : n<N) (hu : mult 2 n<2^36) : EitherCross N := by
  obtain ⟨d,hd,hf⟩ := failure (H:=12000) (C:=2^36) (k:=2) hn hu
  have hd₀ : 2500000<d := lt_of_not_ge fun hh => hf.low.not_ge (wide_seed (d:=d) hf.start hh)
  by_cases hj : Joint d
  · exact .inl ⟨d,hd₀,by omega,hf,hj⟩
  have hp : ∃ p ∈ d.primeFactors, 12000≤d/p := by
    by_contra! h
    have hn₁ : a d < 2^36*M d := hf.step (by decide) (by omega) (by omega)
    have hn₂ := no_all_small (show 1664100<d by omega) (fun q hq => by have := h q hq;omega)
    omega
  obtain ⟨p,hp,hz⟩ := hp
  have ha : ∀ q ∈ d.primeFactors, q≠p → d/q<12000 := by
    intro q hq hqp
    by_contra! h
    exact hj ⟨q,p,hq,hp,hqp,h,hz⟩
  exact one_large_low hd₀ (by omega) (Nat.prime_of_mem_primeFactors hp)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm ha hf

end A211384Jump17
#print axioms A211384Jump17.three_first
#print axioms A211384Jump17.two_first
