import A211384Track22OffsetLPeriodicChain

/-!
# Uniform valuation bounds at each fixed prime, including at even indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.offset_even_uniform (hg : AboveTwo) (b : Nat)
    (hp : IsPrime p) (ho : ¬2∣p) (t : Nat) :
    ∃ w, ∀ n i k, Prior n → 0<i → i≤t → 2*(2^i*p^k)<n → Q 2 (2^i*p^k)≤b → k<w := by
  induction t with
  | zero => exact ⟨0,by intros;omega⟩
  | succ t ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := hg.offset_even_prime_power b hp ho (by omega : 0<t+1)
    refine ⟨u+v,?_⟩
    intro n i k h hi ht hn hc
    by_cases he : i=t+1
    · subst i;have := hv n k h hn hc;omega
    have := hu n i k h hi (by omega) hn hc
    omega

theorem AboveTwo.offset_prime_bound (hg : AboveTwo) (b : Nat) (hp : IsPrime p) :
    ∃ w, ∀ n x k, Prior n → 0<x → 2*x<n → Q 2 x≤b → p^k∣x → k<w := by
  obtain ⟨u,hu⟩ := hg.two_power_bound b
  by_cases he : p=2
  · subst p;exact ⟨u,hu⟩
  have hp' := hp.large
  have ho := odd_prime_not_even hp (by omega)
  obtain ⟨v,hv⟩ := hg.triples.power_bound b
  obtain ⟨w,hw⟩ := hg.offset_even_uniform b hp ho u
  refine ⟨v+w+3,?_⟩
  intro n x k h hx hn hc hd
  by_cases hf : 2∣x
  · obtain ⟨i,y,hy,hh⟩ := strip_power hx twoPrime
    have hi : 0<i := by
      by_cases he' : i=0
      · rw [he',Nat.pow_zero,Nat.one_mul] at hy;subst y;contradiction
      omega
    have ht := hu n x i h hx hn hc ⟨y,hy⟩
    rw [hy] at hd
    have he' := (((twoPrime.coprime_of_not_dvd ho).symm.pow_left k).pow_right i).dvd_of_dvd_mul_left hd
    obtain ⟨d,h₁⟩ := he'
    have hd' : ¬2∣d := fun he' => hh (Nat.dvd_trans he' ⟨p^k,h₁.trans (Nat.mul_comm ..)⟩)
    have h₀ : x=d*(2^i*p^k) := by rw [hy,h₁];ac_rfl
    have h₂ := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (by omega : 0<p) (n:=k))
    have h₃ := Nat.lt_two_pow_self (n:=i)
    have h₄ := Nat.le_mul_of_pos_left (2^i*p^k) (by omega : 0<d)
    rw [h₀] at hn hc
    have ha := Nat.le_trans (h.scale twoPrime (by omega) (by omega) (.inr hd') hn) hc
    have := hw n i k h hi (by omega) (by omega) ha
    omega
  by_cases hk : 3≤k
  · have := hv n x p k h hp hk hf hd hn hc
    have := Nat.lt_two_pow_self (n:=k)
    have := Nat.pow_le_pow_left (by omega : 2≤p) k
    omega
  omega

theorem AboveTwo.offset_primes_uniform (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b →
      IsPrime p → p<t → p^k∣x → k<w := by
  induction t with
  | zero => exact ⟨0,by intros;omega⟩
  | succ t ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases hp : IsPrime t
    · obtain ⟨v,hv⟩ := hg.offset_prime_bound b hp
      refine ⟨u+v,?_⟩
      intro n x p k h hx hn hc hp' ht hd
      by_cases he : p=t
      · subst p;have := hv n x k h hx hn hc hd;omega
      have := hu n x p k h hx hn hc hp' (by omega) hd
      omega
    refine ⟨u,?_⟩
    intro n x p k h hx hn hc hp' ht hd
    have : p≠t := fun he => hp (he ▸ hp')
    exact hu n x p k h hx hn hc hp' (by omega) hd

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_even_uniform
#print axioms A211384Rounding.AboveTwo.offset_prime_bound
#print axioms A211384Rounding.AboveTwo.offset_primes_uniform
