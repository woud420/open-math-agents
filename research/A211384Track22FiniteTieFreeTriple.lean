import A211384Track22FiniteTieFreeUniform

/-!
# Every small prime in the triple contributes a superpolynomial prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TiePowerTriple (d b m : Nat) := ∃ (p x : Nat) (l : List Nat) (f t : Nat → Nat),
  d=p*x ∧ TieLeast p d ∧ TieThird p l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣K p x ∧
    t i∣multiplier (p*f i) ∧
    (t i≤b → ∃ j, d^(m+1)<t i^j ∧ t i^j∣tieAt p x (f i) ∧
      t i^j∣Q p (f i) ∧ t i^j∣K p x)) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TieFresh.strengthen (h : TieFresh d b (tieCapital b m d)) (hd : 0<d) :
    TiePowerTriple d b m := by
  obtain ⟨p,x,l,f,t,rfl,hp,ht,hh,he⟩ := h
  refine ⟨p,x,l,f,t,rfl,hp,ht,?_,he⟩
  intro i hi
  obtain ⟨hv,hu,hr,hk,hg,hm,_⟩ := hh i hi
  have hx := Nat.pos_of_mul_pos_left hd
  have hp' := hp.1.large
  have hi' := Nat.pos_of_dvd_of_pos hv.dvd hx
  have hf := Nat.pos_of_dvd_of_pos hu hi'
  have hf' := Nat.dvd_trans hu hv.dvd
  have hf'' := Nat.lt_of_le_of_lt (Nat.le_of_dvd hi' hu) (hv.lt hx)
  refine ⟨hv,hu,hr,hg,hk,?_⟩
  intro hb
  obtain ⟨j,hj,hh⟩ := tie_extra_high hr (tie_at_pos (by omega) hf) hm hb
  refine ⟨j,hj,hh,Nat.dvd_trans hh ?_,Nat.dvd_trans hh (tie_at_K hp' hx hf hf'' hf')⟩
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hf))).mpr
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (divides hf')

theorem tie_power_triple_uniform (b c k m : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → TiePowerTriple d b m := by
  obtain ⟨w,hw⟩ := tie_fresh_capital b c k m hb
  exact ⟨w+1,fun n d u v h hd hu hv hn hc=>
    (hw n d u v h (by omega) hu hv hn hc).strengthen (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.TieFresh.strengthen
#print axioms A211384Rounding.tie_power_triple_uniform
