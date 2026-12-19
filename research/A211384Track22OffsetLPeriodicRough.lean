import A211384Track22OffsetLPeriodicSmooth

/-!
# Producing odd indices free of small divisors from shifted powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_even_restrict (h : Prior n) (hp : IsPrime p) (ho : ¬2∣p)
    (hi : 0<i) (hk : j≤k) (hn : 2*(2^i*p^k)<n) (hc : Q 2 (2^i*p^k)≤b) :
    2^i*p^j≤2^i*p^k ∧ Q 2 (2^i*p^j)≤b := by
  have hy := hp.large
  have hv := Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_of_le hy hk)
  have hs := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (by omega : 0<p) (n:=j))
  have hx := Nat.lt_two_pow_self (n:=i)
  have hd : ¬2∣p^(k-j) := fun he => by
    have := ((twoPrime.coprime_of_not_dvd ho).pow_right (k-j)).dvd_of_dvd_mul_left
      (by rw [Nat.mul_one];exact he : 2∣p^(k-j)*1)
    contradiction
  have he : p^(k-j)*(2^i*p^j)=2^i*p^k := by
    rw [Nat.mul_left_comm,←Nat.pow_add,show k-j+j=k by omega]
  have hf := h.scale twoPrime (by omega : 1<2^i*p^j) (Nat.pow_pos (by omega : 0<p))
    (.inr hd) (by rw [he];exact hn)
  rw [he] at hf
  exact ⟨hv,Nat.le_trans hf hc⟩

theorem offset_high_multiple (t : Nat) :
    ∃ m, 1<m ∧ ∀ p, 1<p → p≤t → p∣m := by
  induction t with
  | zero => exact ⟨2,by decide,by intros;omega⟩
  | succ t ih =>
    obtain ⟨m,hm,hh⟩ := ih
    have := Nat.le_mul_of_pos_right m (by omega : 0<t+1)
    refine ⟨m*(t+1),by omega,?_⟩
    intro p hp ht
    by_cases he : p=t+1
    · subst p;exact Nat.dvd_mul_left ..
    exact Nat.dvd_mul_right_of_dvd (hh p hp (by omega)) _

theorem offset_rough_band (h : Prior n) (hp : IsPrime p) (ho : ¬2∣p)
    (hi : 0<i) (hk : 0<k) (hn : 2*(2^i*p^k)<n)
    (hc : Q 2 (2^i*p^k)≤b) (hx : u≤p)
    (hs : ∀ y, u≤y → 2*y<n → Q 2 y≤b → ¬ThreeDistinct y → Q 2 (y-1)≤b) :
    OddBand n b (2^i*p^k-1) := by
  have hy := hp.large
  have hh := Nat.pow_le_pow_of_le hy hk
  rw [Nat.pow_one] at hh
  have hl := Nat.le_mul_of_pos_left (p^k) (Nat.pow_pos (by decide : 0<2) (n:=i))
  have hd := Nat.pow_dvd_pow 2 hi
  rw [Nat.pow_one] at hd
  have hd' := Nat.dvd_mul_right_of_dvd hd (p^k)
  have := Nat.mul_le_mul (by have := Nat.lt_two_pow_self (n:=i);omega : 2≤2^i) hh
  exact ⟨h,⟨by omega,by omega,hs _ (by omega) hn hc (offset_not_three hp i k)⟩,by omega⟩

theorem offset_rough_factor (hp : 1<p) (hk : 0<k) (hm : m∣p^k-1)
    (hr : IsPrime r) (hd : r∣2*p^k-1) : ¬r∣m := by
  intro he
  have hh := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans he hm) 2
  rw [Nat.mul_sub_one] at hh
  have hx := Nat.one_lt_pow (by omega : k≠0) hp
  have := Nat.dvd_sub hd hh
  rw [show 2*p^k-1-(2*p^k-2)=1 by omega] at this
  have := Nat.dvd_one.mp this
  have := hr.large
  omega

end A211384Rounding
#print axioms A211384Rounding.offset_even_restrict
#print axioms A211384Rounding.offset_high_multiple
#print axioms A211384Rounding.offset_rough_band
#print axioms A211384Rounding.offset_rough_factor
