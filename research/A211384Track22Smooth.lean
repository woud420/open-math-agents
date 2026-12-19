import A211384Track22OddTriple

/-!
# Odd indices with all prime divisors bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def Smooth (x u : Nat) := ∀ p, IsPrime p → p∣x → p<u

def SmallPowers (x v : Nat) := ∀ p k, IsPrime p → p^k∣x → p^k≤v

theorem strip_power (hx : 0<x) (hp : IsPrime p) :
    ∃ k y, x=p^k*y ∧ ¬p∣y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hd : p∣x
    · obtain ⟨d,hd⟩ := hd
      have hv := Nat.pos_of_mul_pos_left (hd ▸ hx : 0<p*d)
      obtain ⟨k,y,he,hh⟩ := ih d (by rw [hd];exact lt_index hp.large hv) hv
      exact ⟨k+1,y,by rw [hd,he,Nat.pow_succ',Nat.mul_assoc],hh⟩
    exact ⟨0,x,by simp,hd⟩

theorem smooth_bound (hx : 0<x) (hv : 0<v) (hs : Smooth x u) (hk : SmallPowers x v) :
    x≤v^u := by
  induction u generalizing x with
  | zero =>
    by_cases he : 1<x
    · obtain ⟨p,hp,hd⟩ := prime_factor he
      have := hs p hp hd
      omega
    rw [Nat.pow_zero]
    omega
  | succ u ih =>
    by_cases he : IsPrime u ∧ u∣x
    · obtain ⟨k,y,hy,hn⟩ := strip_power hx he.1
      have hd : y∣x := by rw [hy];exact Nat.dvd_mul_left ..
      have hs' : Smooth y u := by
        intro p hp ht
        have := hs p hp (Nat.dvd_trans ht hd)
        have : p≠u := fun h => hn (h ▸ ht)
        omega
      have hk' : SmallPowers y v := fun p j hp ht => hk p j hp (Nat.dvd_trans ht hd)
      have hh := ih (Nat.pos_of_dvd_of_pos hd hx) hs' hk'
      have ht := hk u k he.1 ⟨y,hy⟩
      rw [hy,Nat.pow_succ']
      exact Nat.mul_le_mul ht hh
    have hs' : Smooth x u := by
      intro p hp hd
      have := hs p hp hd
      have : p≠u := fun h => he (h ▸ And.intro hp hd)
      omega
    exact Nat.le_trans (ih hx hs' hk) (Nat.pow_le_pow_right hv (by omega))

theorem TripleGrowth.large_factor (hg : TripleGrowth) (b u : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → ¬2∣x → Q 2 x≤b →
      ∃ r, IsPrime r ∧ r∣x ∧ u≤r := by
  obtain ⟨t,ht⟩ := hg.power_bound b
  let v := 1+t+(u+1)^2
  refine ⟨v^u+1,?_⟩
  intro n x h hx hy ho hc
  apply Classical.byContradiction
  intro hn
  have hs : Smooth x u := fun p hp hd => Nat.lt_of_not_ge fun he => hn ⟨p,hp,hd,he⟩
  have hk : SmallPowers x v := by
    intro p k hp hd
    unfold v
    by_cases hl : 3≤k
    · have := ht n x p k h hp hl ho hd hy hc
      omega
    by_cases he : k=0
    · rw [he,Nat.pow_zero];omega
    have hg : p≤u+1 := by
      have hv := Nat.pow_dvd_pow p (by omega : 1≤k)
      rw [Nat.pow_one] at hv
      have := hs p hp (Nat.dvd_trans hv hd)
      omega
    have := Nat.le_trans (Nat.pow_le_pow_left hg k)
      (Nat.pow_le_pow_right (by omega : 0<u+1) (by omega : k≤2))
    omega
  have := smooth_bound (by omega : 0<x) (by unfold v;omega : 0<v) hs hk
  omega

end A211384Rounding
#print axioms A211384Rounding.strip_power
#print axioms A211384Rounding.smooth_bound
#print axioms A211384Rounding.TripleGrowth.large_factor
