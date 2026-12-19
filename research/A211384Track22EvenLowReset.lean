import A211384Track22EvenLowBound

/-!
# A forced odd reset just before twice the larger prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.even_low_rise (hg : AboveTwo) (b c d : Nat) :
    ∃ w, ∀ n p q, Prior n → IsPrime p → IsPrime q → 3≤p → p<q → w≤q →
      2*(2*(p*q))<n → Q 2 (2*(p*q))≤b → a (2*(p*q))≤c*modulus (2*(p*q)) →
      Q 2 (2*q-1)≤b ∧ d*a (2*q-2)<a (2*q-1) := by
  obtain ⟨t,ht⟩ := hg.even_low_bound b c (b*d)
  obtain ⟨u,hu⟩ := hg.low_previous b
  refine ⟨t+u+3,?_⟩
  intro n p q h hp hq hl hk hx hn hc hm
  have h₀ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have he := ht n p q h hp hq hl hk (by omega) hn hc hm
  have hh := h.scale twoPrime (by omega : 1<2*q) (by omega : 0<p)
    (.inr (odd_prime_not_even hp hl)) (by rwa [Nat.mul_left_comm p])
  rw [Nat.mul_left_comm p] at hh
  have ha := hu n (2*q) h (by omega) (by omega) (Nat.le_trans hh hc)
    (no_three_pair twoPrime hq)
  have hb := Nat.mul_le_mul_right (a (2*q-1)) ha
  rw [quot] at hb
  rw [Nat.mul_assoc] at he
  exact ⟨ha, Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le he
    (Nat.le_trans (term_mono (by omega : 2*q≤2*(2*q-1))) hb))⟩

def OddReset (b d y : Nat) :=
  Q 2 y≤b ∧ b<Q 2 (y-1) ∧ d*a (y-1)<a y ∧ a y=modulus y ∧
    ¬3∣y ∧ ¬5∣y ∧ ThreeDistinct y ∧
    ¬∃ i j k, IsPrime i ∧ IsPrime j ∧ IsPrime k ∧ y=i*(j*k)

theorem AboveTwo.even_low_reset (hg : AboveTwo) (b c d : Nat) :
    ∃ w, ∀ n p q, Prior n → IsPrime p → IsPrime q → 3≤p → p<q → w≤q →
      2*(2*(p*q))<n → Q 2 (2*(p*q))≤b → a (2*(p*q))≤c*modulus (2*(p*q)) →
      q%3=1 ∧ q%5≠3 ∧ OddReset b d (2*q-1) := by
  obtain ⟨t,ht⟩ := hg.even_low_rise b c (b+d+2)
  obtain ⟨u,hu⟩ := hg.odd_small_back b
  obtain ⟨v,hv⟩ := hg.low_previous b
  obtain ⟨s,hs⟩ := hg.odd_pqr_predecessor b
  refine ⟨t+u+v+s+10,?_⟩
  intro n p q h hp hq hl hk hx hn hc hm
  have h₀ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have h₁ : ¬3∣q := by intro he;rcases hq.factors 3 he with he|he <;> omega
  let y := 2*q-1
  have hy : y=2*q-1 := rfl
  obtain ⟨ha,hb⟩ := ht n p q h hp hq hl hk (by omega) hn hc hm
  rw [show 2*q-2=y-1 by omega,←hy,Nat.add_mul,Nat.add_mul] at hb
  have h₂ : b<Q 2 (y-1) := by
    apply Nat.lt_of_not_ge
    intro he
    have hh := Nat.mul_le_mul_right (a (y-1)) he
    rw [quot] at hh
    have := term_mono (by omega : y≤2*(y-1))
    omega
  have h₃ : ¬(3∣y ∨ 5∣y) := fun he => Nat.not_le_of_lt h₂
    (Nat.le_trans (hu n y h (by omega) (by omega) (by omega) he ha) ha)
  have h₄ : ThreeDistinct y := Classical.byContradiction fun he =>
    Nat.not_le_of_lt h₂ (hv n y h (by omega) (by omega) ha he)
  rw [←hy] at ha ⊢
  refine ⟨by omega,by omega,ha,h₂,by omega,high_reset (by omega) (by omega),
    by omega,by omega,h₄,?_⟩
  rintro ⟨i,j,k,hi,hj,hk,he⟩
  have he' : ¬2∣i*(j*k) := by omega
  have hi' := hi.large
  have hj' := hj.large
  have hk' := hk.large
  have ho₁ : ¬2∣i := fun hd => he' (Nat.dvd_trans hd (Nat.dvd_mul_right ..))
  have ho₂ : ¬2∣j*k := fun hd => he' (Nat.dvd_trans hd (Nat.dvd_mul_left ..))
  have ho₃ : ¬2∣j := fun hd => ho₂ (Nat.dvd_trans hd (Nat.dvd_mul_right ..))
  have ho₄ : ¬2∣k := fun hd => ho₂ (Nat.dvd_trans hd (Nat.dvd_mul_left ..))
  have h₅ := hs n i j k h hi hj hk (by omega) (by omega) (by omega) (by omega)
    (by omega) (by rwa [←he])
  rw [←he] at h₅
  exact Nat.not_le_of_lt h₂ (Nat.le_trans h₅ ha)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.even_low_rise
#print axioms A211384Rounding.AboveTwo.even_low_reset
