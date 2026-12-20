import A211384Track22FiniteFourthGlobal

/-!
# Descent if every exceptional factor is below a fixed power of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_global (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hl : i=Nat.log 2 (Nat.sqrt z)) (hj : 12≤Nat.log 2 i+1)
    (hk : 2≤k) (ht : z<(p^k+1)^(k+1)) (ha : b=25344) :
    ∃ r∈z.primeFactors,r≠p ∧ r≤p^k ∧ z<spanRisePart p z r^b := by
  by_contra! hn
  have hw : ∀ r∈rungFront p z k,spanRisePart p z r^b≤z := by
    intro r hr
    obtain ⟨hr,hv,hh⟩ := Finset.mem_filter.mp hr
    exact hn _ hr hh hv
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p)
    (Nat.zero_lt_of_lt h.pair.right.large))
  obtain ⟨u,hu,hd,hb⟩ := root_find (by omega : 0<p) h.base (by omega : 0<b)
    (h.before.root_scale h.base hv hl rfl hj (Finset.card_le_card (Finset.filter_subset _ _)) ha) hw
  have hh' : (1*u)^k≤a (Nat.sqrt z)^(1*k-1) := by
    rw [Nat.one_mul,Nat.one_mul]
    apply le_trans _ (Nat.pow_le_pow_left hb _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right hd (by omega)
  have he := h.root_packet hz hs hf hh hp (by omega : 0<k) hu hd
    (u:=1) (c:=1) (by rw [Nat.pow_one,Nat.one_mul];exact h.root_free hz hs hf hh hp)
    (by omega) hh'
  rw [Nat.one_mul] at he
  have hh' : RungPanel z (p^k) (p^k) k := he
  exact Nat.not_le_of_gt ht (hh'.size (by omega))

theorem Peak.root_global_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (he : ∀ r∈z.primeFactors,r≠p → r≤p^rootIndex p z → spanRisePart p z r^25344≤z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,hn,hv,ht⟩ := h.root_global hz hs hf hh hp rfl hj
    (by unfold rootIndex;omega : 2≤rootIndex p z) (rootIndex_size hp) rfl
  exact Nat.not_lt_of_ge (he r hr hn hv) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.root_global
#print axioms A211384Rounding.Peak.root_global_descent
