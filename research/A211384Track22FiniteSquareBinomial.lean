import A211384Track22FiniteSquareCarry

/-!
# Large primes in a block of consecutive integers

A lower bound on a binomial coefficient forces many prime divisors
larger than twice the block parameter q.
-/
namespace A211384Rounding

open Finset

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private theorem choose_small (hn : 0<n) (hk : k≤n) (_hm : 0<m) :
    let S := (n.choose k).primeFactors
    n.choose k≤n^(n.sqrt+1) * 4^m * n^(S.filter (fun p=>m<p)).card := by
  let S := (n.choose k).primeFactors
  let F (p : Nat) := p^(n.choose k).factorization p
  let T := S.filter (fun p=>¬m<p)
  have h₀ : (∏ p∈S,F p)=(∏ p ∈ S with m<p, F p) * (∏ p∈T,F p) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  have h₁ : (∏ p∈T,F p)=(∏ p ∈ T with p≤n.sqrt, F p) * (∏ p ∈ T with ¬p≤n.sqrt, F p) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  have h₂ : (∏ p ∈ S with m<p, F p)≤n^(S.filter (fun p=>m<p)).card := by
    rw [←prod_const]
    exact prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hn
  have h₃ : (∏ p ∈ T with p≤n.sqrt, F p)≤n^(n.sqrt+1) := by
    have hl : T.filter (fun p=>p≤n.sqrt)⊆range (n.sqrt+1) :=
      fun _ hp=>mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    have hh := card_le_card hl
    rw [card_range] at hh
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right hn hh)
    rw [←prod_const]
    exact prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hn
  have h₄ : (∏ p ∈ T with ¬p≤n.sqrt, F p)≤4^m := by
    have hl : T.filter (fun p=>¬p≤n.sqrt)⊆(range (m+1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨ht,_⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.mem_primeFactors.mp hu).1⟩
    apply Nat.le_trans _ (primorial_le_four_pow m)
    unfold primorial
    apply Nat.le_trans _ (prod_le_prod_of_subset_of_one_le' hl
      (fun p hp _=>(mem_filter.mp hp).2.one_le))
    apply prod_le_prod'
    intro p hp
    have hv := (mem_filter.mp hp).2
    have hx : n<p^2 := by rw [Nat.pow_two];exact Nat.lt_of_not_ge fun he=>hv (Nat.le_sqrt.mpr he)
    have hu := (mem_filter.mp (hl hp)).2.pos
    exact Nat.le_trans (Nat.pow_le_pow_right hu (Nat.factorization_choose_le_one hx))
      (Nat.le_of_eq (Nat.pow_one _))
  have h₅ : n.choose k=∏ p∈S,F p := Nat.prod_primeFactors_pow_factorization (Nat.choose_pos hk).ne'
  rw [h₀,h₁] at h₅
  dsimp only
  rw [Nat.mul_comm (n^(n.sqrt+1)*4^m)]
  exact Nat.le_trans (Nat.le_of_eq h₅) (Nat.mul_le_mul h₂ (Nat.mul_le_mul h₃ h₄))

private theorem small_log (ht : 32≤t) :
    (4*(2*(t+1))^2)^2≤2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [Nat.pow_succ (n:=2) (m:=t)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
    have h₁ : 8*(t+1+1)≤9*(t+1) := by omega
    have h₂ := Nat.pow_le_pow_left h₁ 4
    rw [Nat.mul_pow,Nat.mul_pow] at h₂
    have h₃ : 4*(2*(t+1+1))^2=16*(t+1+1)^2 := by
      rw [Nat.mul_pow,←Nat.mul_assoc]
    have h₄ : 4*(2*(t+1))^2=16*(t+1)^2 := by
      rw [Nat.mul_pow,←Nat.mul_assoc]
    rw [h₃,h₄,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    change 256*(t+1+1)^4≤256*(t+1)^4*2
    omega

theorem choose_many (hn : 0<n) (hk : k≤n) (hq : 2^32≤q)
    (hz : z*z≤q) (hu : n≤q*z) (hd : 2^(8*q)≤n.choose k) :
    q≤(Nat.log 2 q+1)*((n.choose k).primeFactors.filter (fun p=>2*q<p)).card := by
  let t := Nat.log 2 q
  let S := (n.choose k).primeFactors.filter (fun p=>2*q<p)
  have h₀ : 32≤t := Nat.le_log_of_pow_le (by decide) hq
  have h₁ := Nat.le_trans (small_log h₀) (Nat.pow_log_le_self 2 (by omega : q≠0))
  have h₂ : 4*(2*(t+1))^2*z≤q := by
    have h₃ := Nat.mul_le_mul h₁ hz
    rw [←Nat.pow_two q,←Nat.pow_two z,←Nat.mul_pow] at h₃
    exact Nat.le_of_not_lt fun h=>Nat.not_lt_of_ge h₃ (Nat.pow_lt_pow_left h (by decide))
  have h₃ : (n.sqrt+1)^2≤4*n := by
    have := Nat.le_sqrt.mpr (by omega : 1*1≤n)
    have h₄ := Nat.pow_le_pow_left (by omega : n.sqrt+1≤2*n.sqrt) 2
    rw [Nat.mul_pow,Nat.pow_two n.sqrt] at h₄
    exact Nat.le_trans h₄ (Nat.mul_le_mul_left 4 (Nat.sqrt_le _))
  have h₄ : 2*(t+1)*(n.sqrt+1)≤q := by
    have h₅ := Nat.mul_le_mul_left ((2*(t+1))^2) (Nat.le_trans h₃ (Nat.mul_le_mul_left 4 hu))
    rw [←Nat.mul_pow,show (2*(t+1))^2*(4*(q*z))=q*(4*(2*(t+1))^2*z) by ac_rfl] at h₅
    have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₂)
    rw [←Nat.pow_two q] at h₆
    exact Nat.le_of_not_lt fun h=>Nat.not_lt_of_ge h₆ (Nat.pow_lt_pow_left h (by decide))
  have h₅ : n≤2^(2*(t+1)) := by
    have hv := Nat.le_mul_of_pos_right z (by have := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le hn hu);omega : 0<z)
    have h₆ := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) q)
    rw [show 2*(t+1)=t+1+(t+1) by omega,Nat.pow_add]
    exact Nat.le_trans hu (Nat.mul_le_mul h₆ (Nat.le_trans (by omega : z≤q) h₆))
  have h₆ := Nat.mul_le_mul (Nat.mul_le_mul_right (4^(2*q))
    (Nat.pow_le_pow_left h₅ (n.sqrt+1))) (Nat.pow_le_pow_left h₅ S.card)
  have h₇ := Nat.le_trans hd (Nat.le_trans (choose_small hn hk (by omega : 0<2*q)) h₆)
  rw [←Nat.pow_mul,←Nat.pow_mul,show 4=(2:Nat)^2 by decide,←Nat.pow_mul,
    ←Nat.pow_add,←Nat.pow_add] at h₇
  have h₈ := Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge h₇
    (Nat.pow_lt_pow_right (by decide : 1<2) he))
  rw [Nat.mul_assoc 2 (t+1) S.card] at h₈
  change q≤(t+1)*S.card
  omega

end A211384Rounding
#print axioms A211384Rounding.choose_many
