import A211384Track22FourOddSecond

/-!
# Pairing two sequences of doubling steps and reserving one final interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure FoPlan (p k m : Nat) : Prop where
  room : k=0 ∨ 8*2^k+1≤p
  count : k≤p
  small : 2^k≤p
  lower : 4≤m
  upper : m≤8
  span : p≤m*(2*2^k)
  five : m=5 → 8*2^k≤p
  wide : m≠5 → (k=0 ∧ (m+3)*2^k≤p) ∨ (m+4)*2^k≤p
  margin : m≠5 → 5*(m*2^k)≤3*p

theorem fo_plan (hp : 7≤p) (ho : ¬2∣p) : ∃ k m, FoPlan p k m := by
  let k := (p/8).log2
  have hi : 2^k≤p/8 ∨ k=0 ∧ p=7 := by
    by_cases he : p<8
    · right;have : p/8=0 := by omega
      exact ⟨by unfold k;rw [this];rfl,by omega⟩
    exact .inl (Nat.log2_self_le (by omega))
  have hj : p/8<2^k*2 := by rw [← Nat.pow_succ];exact Nat.lt_log2_self
  have hk := Nat.pow_pos (by decide : 0<2) (n:=k)
  have hh : k<2^k := by
    suffices ∀ l : Nat, l<2^l from this k
    intro l
    induction l with
    | zero => decide
    | succ l ih => rw [Nat.pow_succ];omega
  obtain ⟨m,_,h₁,h₂⟩ := ceil_mul (by omega : 0<2*2^k) (by omega : 0<p)
  rw [Nat.mul_left_comm m 2] at h₁ h₂
  have hj' : 2^k≤p := by
    rcases hi with he|⟨he,_⟩
    · omega
    rw [he];omega
  have hm' : 4≤m := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_right (2^k) (by omega : m≤3)
    rcases hi with he|⟨he,_⟩
    · omega
    rw [he,Nat.pow_zero] at this h₁
    omega
  refine ⟨k,m,?_,?_,?_,hm',?_,by rwa [Nat.mul_left_comm m 2],?_,?_,?_⟩
  · omega
  · omega
  · exact hj'
  · apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_right (2^k) (by omega : 9≤m)
    omega
  · intro h₅
    rcases hi with he|⟨he,_⟩
    · omega
    rw [he,Nat.pow_zero,Nat.mul_one] at h₂
    omega
  · intro h₅
    rcases hi with he|⟨he,_⟩
    · right
      rw [Nat.add_mul]
      by_cases hl : m≤4
      · have := Nat.mul_le_mul_right (2^k) hl
        omega
      have := Nat.mul_le_mul_right (2^k) (by omega : 6≤m)
      omega
    left
    rw [he,Nat.pow_zero,Nat.mul_one] at h₂ ⊢
    omega
  intro h₅
  rcases hi with he|⟨he,_⟩
  · by_cases hl : m≤4
    · have := Nat.mul_le_mul_right (2^k) hl
      omega
    have := Nat.mul_le_mul_right (2^k) (by omega : 6≤m)
    omega
  rw [he,Nat.pow_zero,Nat.mul_one] at h₂ ⊢
  omega

end A211384Rounding
#print axioms A211384Rounding.fo_plan
