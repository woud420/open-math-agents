import A211384Track22FiniteGreedyOriginChain

/-!
# The surviving denominator exceeds the entire large-prime contribution
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originTail (p z k : Nat) := ∏ r∈rungRest p z k,Q p (z/r)

theorem origin_tail_pos (hp : 0<p) : 0<originTail p z k :=
  Finset.prod_pos fun _ hr=>q_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1

theorem Peak.origin_tail (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 2≤k) (ht : z<(p^k+1)^(k+1)) :
    originTail p z k^k*a (Nat.sqrt z)^(k-1)≤a (z-1)^k := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have he : ¬RungPack z p k (k-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
    intro hl
    have hv : RungPanel z (p^k) (p^k) k := hl
    exact Nat.not_le_of_gt ht (hv.size (by omega))
  have hr := h.before.rung_rest_roots h.pair.left hz hn
    (h.high_slot (by omega) hs hf hh).2.1 hp (by omega) he
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at hr

theorem Peak.origin_tail_strip (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 2≤k) (ht : z<(p^k+1)^(k+1))
    (he : tieShare p q z∣b*originTail p z k) (hb : 0<b) :
    a (Nat.sqrt z)<(2*b)^2 := by
  have h₀ := h.origin_tail hz hs hf hh hp hk ht
  have h₁ := tie_share_slots h.pair.left.large h.pair.right.large (show 0<z by omega)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos hb (origin_tail_pos (by omega : 0<p))) he
  have hv : a (z-1)<2*b*originTail p z k := by rw [Nat.mul_assoc];omega
  have hw := Nat.pow_lt_pow_left hv (by omega : k≠0)
  rw [Nat.mul_pow,Nat.mul_comm] at hw
  have hl := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h₀ hw)
  by_contra! hu
  exact Nat.not_le_of_gt hl (le_trans (by
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hu _))

end A211384Rounding
#print axioms A211384Rounding.origin_tail_pos
#print axioms A211384Rounding.Peak.origin_tail
#print axioms A211384Rounding.Peak.origin_tail_strip
