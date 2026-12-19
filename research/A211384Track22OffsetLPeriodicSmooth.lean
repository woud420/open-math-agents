import A211384Track22OffsetLPeriodicBound

/-!
# Every low prime has a large prime divisor of its predecessor and a new low odd index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.offset_smooth_bound (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x m, Prior n → 0<x → 2*x<n → Q 2 x≤b →
      m∣x → Smooth m t → m≤w := by
  obtain ⟨u,hu⟩ := hg.offset_primes_uniform b t
  refine ⟨((t+2)^u)^t,?_⟩
  intro n x m h hx hn hc hd hs
  have hm := Nat.pos_of_dvd_of_pos hd hx
  apply smooth_bound hm (Nat.pow_pos (by omega : 0<t+2)) hs
  intro p k hp hk
  by_cases he : k=0
  · rw [he,Nat.pow_zero]
    exact Nat.pow_pos (by omega : 0<t+2)
  have ht : p<t := by
    have := Nat.pow_dvd_pow p (by omega : 1≤k)
    rw [Nat.pow_one] at this
    exact hs p hp (Nat.dvd_trans this hk)
  have hv := hu n x p k h hx hn hc hp ht (Nat.dvd_trans hk hd)
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) k)
    (Nat.pow_le_pow_of_le (by omega) (by omega))

theorem AboveTwo.offset_large_factor (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ p, IsPrime p ∧ p∣x ∧ t≤p := by
  obtain ⟨u,hu⟩ := hg.offset_smooth_bound b t
  refine ⟨u+1,?_⟩
  intro n x h hx hn hc
  apply Classical.byContradiction
  intro he
  have hs : Smooth x t := fun p hp hd => Nat.lt_of_not_ge fun ht => he ⟨p,hp,hd,ht⟩
  have := hu n x x h (by omega) hn hc (Nat.dvd_refl _) hs
  omega

theorem AboveTwo.offset_prime_neighbor (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n q, Prior n → IsPrime q → w≤q → 2*q<n → Q 2 q≤b →
      ∃ p i, IsPrime p ∧ t≤p ∧ p∣q-1 ∧ 0<i ∧ 2^i≤w ∧
        Q 2 (2^i*p)≤b ∧ Q 2 (2^i*p-1)≤b := by
  obtain ⟨u,hu⟩ := hg.low_previous b
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  obtain ⟨w,hw⟩ := hg.offset_large_factor b (t+u+3)
  refine ⟨u+w+2^v+5,?_⟩
  intro n q h hq hx hn hc
  have hv₀ := Nat.pow_pos (by decide : 0<2) (n:=v)
  have ho := odd_prime_not_even hq (by omega)
  have hb := hu n q h (by omega) hn hc (no_three_prime hq)
  obtain ⟨p,hp,hd,ht⟩ := hw n (q-1) h (by omega) (by omega) hb
  obtain ⟨i,y,hy,hh⟩ := strip_power (by omega : 0<q-1) twoPrime
  have hi : 0<i := by
    by_cases he : i=0
    · rw [he,Nat.pow_zero,Nat.one_mul] at hy;omega
    omega
  have ht' := hv n _ i h (by omega) (by omega) hb ⟨y,hy⟩
  have hp' : ¬p∣2 := fun hf => by have := Nat.le_of_dvd (by decide : 0<2) hf;omega
  have he := hd
  rw [hy] at he
  obtain ⟨d,h₁⟩ := ((hp.coprime_of_not_dvd hp').pow_right i).dvd_of_dvd_mul_left he
  have h₂ : ¬2∣d := fun he' => hh (Nat.dvd_trans he' ⟨p,h₁.trans (Nat.mul_comm ..)⟩)
  have h₀ : q-1=d*(2^i*p) := by rw [hy,h₁];ac_rfl
  have h₃ := Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide : 0<2) (n:=i))
  have h₄ := Nat.le_mul_of_pos_left (2^i*p) (by omega : 0<d)
  rw [h₀] at hb
  have hh' := Nat.le_trans (h.scale twoPrime (by omega) (by omega) (.inr h₂) (by omega)) hb
  have h₅ := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : i≤v)
  have h₆ := hu n _ h (by omega) (by omega) hh'
    (by simpa using offset_not_three hp i 1)
  exact ⟨p,i,hp,by omega,hd,hi,by omega,hh',h₆⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_smooth_bound
#print axioms A211384Rounding.AboveTwo.offset_large_factor
#print axioms A211384Rounding.AboveTwo.offset_prime_neighbor
