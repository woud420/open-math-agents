import A211384Dyn19Short

/-!
# A constraint at every prime in the tail with constant doubling quotient three

Every prime in this tail has 2s−1 prime as well. In particular no prime in
this tail is 2 modulo 3. For the surviving samples where Q₂(r)=6,
primality of r+1 forces the exact next two terms in the binary row.
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r s : ℕ}

theorem prime_pair (he : ¬Earlier (4*m)) (hs : 20<s) (hu : s<2*m)
    (hp : s.Prime) (hb : mult 2 (s-1)=3) (hc : mult 2 s=3) :
    (2*s-1).Prime ∧ s%3=1 ∧ a (2*s-1)=a (2*s)-2 := by
  have h₁ := increasing (show 2*(s-1)<2*s-1 by omega)
  have h₂ := increasing (show 2*s-1<2*s by omega)
  have h₃ := mult_eq 2 s
  have h₄ := mult_eq 2 (s-1)
  rw [hc, OMA.A211384.prime_increment _ (by omega) hp] at h₃
  rw [hb] at h₄
  have h₅ : ¬(2*s).Prime := by
    intro hh
    have := (Nat.dvd_prime hh).mp (dvd_mul_right 2 s)
    omega
  have h₆ : a (2*s)≠a (2*s-1)+1 :=
    fun heq => he ⟨2*s,by omega,by omega,h₅,by omega,by omega,heq⟩
  have h₇ : (2*s-1).Prime := by
    by_contra! hh
    exact he ⟨2*s-1,by omega,by omega,hh,by omega,by omega,by
      rw [show 2*s-1-1=2*(s-1) by omega]
      omega⟩
  have h₈ : ¬3∣2*s-1 := fun hd => ((Nat.dvd_prime h₇).mp hd).elim (by omega) (by omega)
  have h₉ : ¬3∣s := fun hd => ((Nat.dvd_prime hp).mp hd).elim (by omega) (by omega)
  exact ⟨h₇,by omega,by omega⟩

theorem tail_pairs (h : Plateau m) (he : ¬Earlier (4*m)) (hr : 3*m≤2*r)
    (hu : r<2*m) (hl : mult 2 r=3) (hs : r<s) (hs' : s<2*m) (hp : s.Prime) :
    (2*s-1).Prime ∧ s%3=1 ∧ a (2*s-1)=a (2*s)-2 := by
  have hh := (triple_plateau h hr hu hl).1
  have hm := (by decide : 200≤2^128).trans h.large
  exact prime_pair he (by omega) hs' hp (hh _ (by omega) (by omega)) (hh _ hs.le hs')

theorem next_prime (h : Plateau m) (he : ¬Earlier (4*m)) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1) (hp : (r+1).Prime) :
    mult 2 r=6 ∧ mult 2 (r+1)=6 ∧ mult 3 t=28 ∧
      a (3*t+1)=a (3*t)+2 ∧ a (t-1)%540=462 := by
  obtain ⟨hi,_,hu,_⟩ := mem_filter.mp ht
  have hl := (mem_Ioc.mp hi).1
  have hm := (by decide : 200≤2^128).trans h.large
  have hs : r+1<2*m := by
    have := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  rcases bivalued h ht hj hr with hh|⟨hv,hg,_,hx,h₁⟩
  · have := (tail_pairs h he (by omega : 3*m≤2*r) (by omega) hh (by omega) hs hp).2.1
    omega
  have h₂ := mult_eq 2 r
  rw [hv,hr] at h₂
  have h₃ := increasing (show 3*t<2*(r+1) by omega)
  have h₄ := increasing (show 2*(r+1)<4*m by omega)
  have h₅ := increasing (show 3*m<3*t-1 by omega)
  rw [h.thrice] at h₅
  rw [h.four] at h₄
  have h₇ := mult_eq 2 (r+1)
  rw [OMA.A211384.prime_increment _ (by omega) hp,Nat.add_sub_cancel] at h₇
  have h₉ := mult_eq 3 (t-1)
  rw [hj.2.1,hg] at h₉
  have h₁₀ := increasing.monotone (show m≤t-1 by omega)
  have h₁₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₁₂ := Nat.lt_of_mul_lt_mul_right
    (show 5*(a r+1)< mult 2 (r+1)*(a r+1) by omega)
  have h₁₃ := Nat.lt_of_mul_lt_mul_right
    (show mult 2 (r+1)*(a r+1)<8*(a r+1) by omega)
  have h₁₄ : 3∣mult 2 (r+1) := by
    have hh := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 (r+1)))
    rw [h₇] at hh
    have hf := (by decide : 3∣a 2).trans (term_dvd (show 2∣r by
      have := (mem_filter.mp ht).2.2.2
      omega))
    exact (Nat.prime_three.dvd_mul.mp hh).resolve_right (by omega)
  rw [show mult 2 (r+1)=6 by omega,show 2*(r+1)=3*t+1 by omega] at h₇
  exact ⟨hv,by omega,hg,by omega,hx⟩

end A211384Dyn19
#print axioms A211384Dyn19.tail_pairs
#print axioms A211384Dyn19.next_prime
