import A211384Jump17Both

/-!
# Shape of a solitary loss above the square of the threshold
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

def Simultaneous (H d : ℕ) : Prop :=
  ∃ p q : ℕ, p ∈ d.primeFactors ∧ q ∈ d.primeFactors ∧ p≠q ∧ H≤d/p ∧ H≤d/q

def Solitary (H p d : ℕ) : Prop :=
  p ∈ d.primeFactors ∧ H≤d/p ∧ ∀ q ∈ d.primeFactors, q≠p → d/q<H

def DeletionCase (H p d : ℕ) : Prop :=
  (∃ i, d=p^(i+1)) ∨
    ∃ i q : ℕ, q.Prime ∧ q≠p ∧ d=p^(i+1)*q ∧ p^(i+1)<H

theorem classify (hn : H*H<n) (hn₁ : 1<n) (hprime : ¬n.Prime) :
    Simultaneous H n ∨ ∃ p, Solitary H p n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : n.minFac∣n := Nat.minFac_dvd _
  have hh : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hl : H≤n/n.minFac := by
    have h := Nat.minFac_sq_le_self (show 0<n by omega) hprime
    have ht : n.minFac ≤ n/n.minFac := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [←sq];exact h)
    have h' := Nat.mul_div_cancel' hd
    by_contra! hy
    have hz : n.minFac≤H := ht.trans hy.le
    have := Nat.mul_le_mul hz hy.le
    omega
  by_cases h : Simultaneous H n
  · exact .inl h
  refine .inr ⟨n.minFac,hh,hl,?_⟩
  intro q hq hqp
  exact lt_of_not_ge fun h' => h ⟨q,n.minFac,hq,hh,hqp,h',hl⟩

theorem Solitary.shape (h : Solitary H p d) (hn : H*H<d) :
    DeletionCase H p d := by
  obtain ⟨hp,hp',hu⟩ := h
  obtain ⟨hp,hdp,hd⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : ∃ q ∈ d.primeFactors, q≠p
  · obtain ⟨q,hq,hqp⟩ := h
    have hx := hu q hq hqp
    obtain ⟨hq,hdq,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨z,hz⟩ := hdq
    rw [hz,Nat.mul_div_cancel_left _ hq.pos] at hx
    have hz₀ : 0<z := Nat.pos_of_mul_pos_left (show 0<q*z by omega)
    have hq' : H<q := by
      by_contra! hh
      have := Nat.mul_le_mul hh hx.le
      omega
    have hzp : p∣z := by
      rw [hz] at hdp
      exact (hp.dvd_mul.mp hdp).resolve_left
        (fun hh => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hh).symm)
    have hz' : z=p^z.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hz₀.ne'
      intro t ht htz
      have ht' : t ∈ d.primeFactors := Nat.mem_primeFactors.mpr
        ⟨ht,by rw [hz];exact dvd_mul_of_dvd_right htz _,hd⟩
      by_contra htp
      have h₁ := hu t ht' htp
      obtain ⟨u,hu⟩ := htz
      have hu' := Nat.pos_of_mul_pos_left (show 0<t*u by omega)
      rw [hz,hu,mul_left_comm,Nat.mul_div_cancel_left _ ht.pos] at h₁
      have := Nat.le_mul_of_pos_right q hu'
      omega
    cases he : z.primeFactorsList.length with
    | zero =>
      rw [he,pow_zero] at hz'
      have := Nat.le_of_dvd hz₀ hzp
      have := hp.two_le
      omega
    | succ i =>
      rw [he] at hz'
      exact .inr ⟨i,q,hq,hqp,by rw [hz,hz',mul_comm],by omega⟩
  have h₂ : d=p^d.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hd
    intro t ht htd
    exact Classical.byContradiction fun ht' => h ⟨t,Nat.mem_primeFactors.mpr ⟨ht,htd,hd⟩,ht'⟩
  cases he : d.primeFactorsList.length with
  | zero =>
    rw [he,pow_zero] at h₂
    have := Nat.le_of_dvd (show 0<d by omega) hdp
    have := hp.two_le
    omega
  | succ i =>
    rw [he] at h₂
    exact .inl ⟨i,h₂⟩

theorem Solitary.cost (h : Solitary H p d) (hn : H*H<d) (hb : 0<B)
    (hc : ∀ i, p^(i+1)<H → mult p (p^i) ≤ B) : M d ≤ B * a (d/p) := by
  have hp := Nat.prime_of_mem_primeFactors h.1
  rcases h.shape hn with ⟨i,hi⟩|⟨i,q,hq,hqp,hd,hl⟩
  · rw [hi,show p^(i+1)/p=p^i by rw [pow_succ',Nat.mul_div_cancel_left _ hp.pos]]
    exact (power_modulus hp i).trans (Nat.le_mul_of_pos_left _ hb)
  have hp₀ := hp.pos
  have hv := mult_lower (show 0<p^i by positivity) p
  have ha : d=p*(p^i*q) := by rw [hd,pow_succ',mul_assoc]
  have hh : d/p=p^i*q := by rw [ha,Nat.mul_div_cancel_left _ hp.pos]
  have hz : 0<p^i*q := Nat.mul_pos (by positivity) hq.pos
  have hP : M d ∣ mult p (p^i) * a (p^i*q) := by
    apply A211384Drop.from_cofactors (by omega)
    intro s hs
    obtain ⟨hs,hsd,_⟩ := Nat.mem_primeFactors.mp hs
    rw [hd] at hsd
    rcases hs.dvd_mul.mp hsd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow h),hh]
      exact dvd_mul_left ..
    rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h,hd,Nat.mul_div_cancel _ hq.pos,pow_succ',mult_eq]
    exact Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_right ..))
  rw [hh]
  exact (Nat.le_of_dvd (Nat.mul_pos (hp.pos.trans_le hv) (pos _ hz)) hP).trans
    (Nat.mul_le_mul_right _ (hc i hl))

end A211384Jump17
#print axioms A211384Jump17.classify
#print axioms A211384Jump17.Solitary.shape
#print axioms A211384Jump17.Solitary.cost
