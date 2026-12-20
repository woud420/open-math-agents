import A211384Track22FiniteTieFreeLcm

/-!
# Every marked source can avoid the entire initial interval of terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_small_factors (h : TieFresh d b c) (hd : 0<d)
    (hv : ∀ i, 0< i → i≤w → a i∣c) :
    ∃ (p x : Nat) (l : List Nat) (f t : Nat → Nat),
      d=p*x ∧ TieLeast p d ∧ TieThird p l ∧
      (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣multiplier (p*f i) ∧
        t i∣K p x ∧ w<p*f i ∧ ¬a (p*f i)∣c) ∧
      (∀ i∈l, ∀ j∈l, i≠j →
        TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
        ∀ k, (x/j)^k∣x → (x/j)^k∣f i) := by
  obtain ⟨p,x,l,f,t,rfl,hp,ht,hh,he⟩ := h
  refine ⟨p,x,l,f,t,rfl,hp,ht,?_,he⟩
  intro i hi
  obtain ⟨hu,hq,hr,hk,hg,hm,_⟩ := hh i hi
  have hx := Nat.pos_of_mul_pos_left hd
  have hp' := hp.1.large
  have hf := Nat.pos_of_dvd_of_pos (Nat.dvd_trans hq hu.dvd) hx
  have ht : ¬a (p*f i)∣c := by
    intro hj
    have hd : tieAt p x (f i)∣1*c := by rw [Nat.one_mul];exact Nat.dvd_trans (residual_dvd ..) hj
    have hh' := Nat.eq_one_of_dvd_one (Nat.dvd_trans hm
      ((residual_spec (tie_at_pos (by omega) hf)).mpr hd))
    have := hr.large
    omega
  exact ⟨hu,hq,hr,hk,hg,Nat.lt_of_not_ge (fun hi=>ht (hv _ (Nat.mul_pos (by omega) hf) hi)),ht⟩

theorem tie_initial_uniform (b c k : Nat) (hb : 3≤b) :
    ∃ r, ∀ n d u v w, Prior n → r≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → 80*w≤d.log2 →
      TieFresh d b (a (Nat.lcmUpto w)) := by
  obtain ⟨r,hr⟩ := tie_early_uniform b c k 0 hb
  refine ⟨r+1,?_⟩
  intro n d u v w h hd hu hv hn hc hw
  have hh : Nat.lcmUpto w^8≤d := by
    apply Nat.le_trans (Nat.pow_le_pow_left (tie_lcm_limit w) 8)
    rw [←Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 10*w*8≤d.log2))
      (Nat.log2_self_le (by omega))
  exact hr _ d u v _ _ h (by omega) hu hv hn hc (Nat.lcmUpto_pos _) hh
    (positive (Nat.lcmUpto_pos w)) (by simp)

end A211384Rounding
#print axioms A211384Rounding.tie_small_factors
#print axioms A211384Rounding.tie_initial_uniform
