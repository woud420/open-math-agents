import A211384Track22OffsetLPeriodicSmooth

/-!
# Descending to a large prime through a scaled neighbor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.offset_prime_scale (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n q, Prior n → IsPrime q → w≤q → 2*q<n → Q 2 q≤b →
      ∃ p i, IsPrime p ∧ t≤p ∧ 2^i*p∣q-1 ∧ 0<i ∧ 2^i≤w ∧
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
  exact ⟨p,i,hp,by omega,⟨d,h₀.trans (Nat.mul_comm ..)⟩,hi,by omega,hh',h₆⟩



theorem scale_half (hx : 0<x) (hd : y∣x) (he : y≠x) : 2*y≤x := by
  obtain ⟨k,rfl⟩ := hd
  have : 2≤k := by
    by_cases h : k=1
    · simp [h] at he
    have := Nat.pos_of_mul_pos_left hx
    have := Nat.pos_of_mul_pos_right hx
    omega
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ this

theorem prime_scale_half (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (h₁ : 3<p) (h₂ : 3<q) (h₃ : 3<r) (hd : 2^i*p∣q-1)
    (he : r∣2^i*p-1) : 2*r<q := by
  have hx := Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide : 0<2) (n:=i))
  have hy := Nat.le_of_dvd (by omega : 0<q-1) hd
  have hz := Nat.le_of_dvd (by omega : 0<2^i*p-1) he
  by_cases hm : r=2^i*p-1
  · by_cases hn : 2^i*p=q-1
    · have ha : ¬3∣q := fun h => by rcases hq.factors _ h with h|h <;> omega
      have hb : ¬3∣r := fun h => by rcases hr.factors _ h with h|h <;> omega
      have hc : ¬3∣p := fun h => by rcases hp.factors _ h with h|h <;> omega
      have hh : 3∣2^i*p := by omega
      exact False.elim (hc (((threePrime.coprime_of_not_dvd (by decide : ¬3∣2)).pow_right i).dvd_of_dvd_mul_left hh))
    have := scale_half (by omega) hd hn
    omega
  have := scale_half (by omega) he hm
  omega

theorem AboveTwo.prime_half (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n q, Prior n → IsPrime q → w≤q → 2*q<n → Q 2 q≤b →
      ∃ r, IsPrime r ∧ t≤r ∧ 2*r<q ∧ Q 2 r≤b := by
  obtain ⟨u,hu⟩ := hg.offset_large_factor b (t+4)
  obtain ⟨v,hv⟩ := hg.offset_prime_scale b (u+4)
  refine ⟨v+4,?_⟩
  intro n q h hq h₀ hn hc
  obtain ⟨p,i,hp,h₁,hd,hi,_,_,hb⟩ := hv n q h hq (by omega) hn hc
  have hx := Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide : 0<2) (n:=i))
  have hy := Nat.le_of_dvd (by omega : 0<q-1) hd
  obtain ⟨r,hr,he,h₂⟩ := hu n _ h (by omega) (by omega) hb
  have hh := Nat.pow_dvd_pow 2 hi
  rw [Nat.pow_one] at hh
  have hf := Nat.dvd_mul_right_of_dvd hh p
  exact ⟨r,hr,by omega,prime_scale_half hp hq hr (by omega) (by omega) (by omega) hd he,
    Nat.le_trans (h.odd_divisor hr.large (by omega) he (by omega)) hb⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_prime_scale
#print axioms A211384Rounding.scale_half
#print axioms A211384Rounding.prime_scale_half
#print axioms A211384Rounding.AboveTwo.prime_half
