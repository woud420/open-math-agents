import A211384Track22FiniteTieSupplyPower

/-!
# Descent unless three deep rows supply pairwise coprime stretched exponential factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_private_descent (r s : Nat) (hs' : 0<s) :
    ∃ w, ∀ p q x, Peak p q (r*x) → TieLeast r (r*x) → w≤x → ¬Nat.Prime (r*x) →
      (test p q (r*x)).oneSided (a (r*x-1)+2) →
      a (r*x-1)<2*(slots p q (r*x)+1) → x≤(a (r*x-1)).log2^s →
      ¬TiePrivateExp r x s → FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  obtain ⟨w,hw⟩ := tie_private_uniform r s hs'
  refine ⟨w+27,?_⟩
  intro p q x h hr hx hc hs hh he hn'
  have hr' := hr.1.large
  have hu := Nat.mul_le_mul_right x hr'
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht := h.modulus_square_high (by omega) hs hf hh
  rw [Nat.pow_two] at ht
  exact hn' (hw _ x (r*x-1) (r*x-1) h.before hr (by omega)
    (by omega) (by omega) (by omega) (by omega) ht he)

theorem TiePrivateExp.compulsory (h : TiePrivateExp p x s) (hp : 1<p)
    (ht : (4*(t+1))^(2*s*(2*s+1))<x) :
    ∃ i j r u v w,
      TieStrong p x (2^t) (2*s) i ∧ TieStrong p x (2^t) (2*s) j ∧
      TieStrong p x (2^t) (2*s) r ∧ ¬i∣j ∧ ¬j∣r ∧ ¬r∣i ∧
      2^t<u ∧ 2^t<v ∧ 2^t<w ∧ u∣multiplier (p*i) ∧ v∣multiplier (p*j) ∧
      w∣multiplier (p*r) ∧ Nat.Coprime u v ∧ Nat.Coprime v w ∧ Nat.Coprime w u ∧
      u*v*w∣K p x := by
  obtain ⟨b,hb,l,f,e,hl,ho,he,hh⟩ := h
  obtain _|⟨i,_|⟨j,_|⟨r,l⟩⟩⟩ := l <;> try simp at hl
  have hv : t<b := by
    by_contra! h
    exact Nat.not_lt_of_ge (Nat.le_trans hb (Nat.pow_le_pow_left (by omega) _)) ht
  have hw := Nat.pow_le_pow_right (by decide : 0<2) hv.le
  have hp : ∀ y∈i::j::r::l, TieStrong p x (2^t) (2*s) (f y) ∧
      2^t<e y ∧ e y∣multiplier (p*f y) ∧ e y∣K p x := by
    intro y hy
    obtain ⟨⟨⟨hu,hd,hv,hx,ht,_⟩,hh⟩,_,he,hm,hk,_⟩ := (he _ hy).2
    have := Nat.mul_le_mul_right (f y) hp
    exact ⟨⟨⟨hu,hd,hv,hx,Nat.lt_of_le_of_lt hw ht,
      shift_mult_le (by omega) (Nat.lt_of_le_of_lt hw ht)⟩,hh⟩,Nat.lt_of_le_of_lt hw he,hm,hk⟩
  have hi : i∈i::j::r::l := .head _
  have hj : j∈i::j::r::l := .tail _ (.head _)
  have hr : r∈i::j::r::l := .tail _ (.tail _ (.head _))
  have hj' := (List.pairwise_cons.mp ho).1 j (.head _)
  have hr' := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 r (.head _)
  obtain ⟨hi₁,hi₂,hi₃,hi₄⟩ := hp _ hi
  obtain ⟨hj₁,hj₂,hj₃,hj₄⟩ := hp _ hj
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := hp _ hr
  obtain ⟨hu,hv⟩ := hh _ hi _ hj (by omega)
  obtain ⟨hw,hz⟩ := hh _ hj _ hr (by omega)
  obtain ⟨hm,hn⟩ := hh _ hr _ hi (by omega)
  exact ⟨_,_,_,_,_,_,hi₁,hj₁,hr₁,hu,hw,hm,hi₂,hj₂,hr₂,hi₃,hj₃,hr₃,hv,hz,hn,
    (hn.symm.mul_left hz).mul_dvd_of_dvd_of_dvd (hv.mul_dvd_of_dvd_of_dvd hi₄ hj₄) hr₄⟩

end A211384Rounding
#print axioms A211384Rounding.tie_private_descent
#print axioms A211384Rounding.TiePrivateExp.compulsory
