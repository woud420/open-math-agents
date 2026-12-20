import A211384Track22FiniteTieSliceShiftDense

/-!
# A strengthened obstruction with full powers at every other chosen deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieModContact (d v b : Nat) := ∃ (p x : Nat) (l : List Nat) (f : Nat → Nat),
  d=p*x ∧ TieLeast p d ∧ TieContact p v l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TieModMinimal.trace {l : List Nat} (h : TieModMinimal p x (Nat.factorial b) l)
    (hp : TieLeast p (p*x)) (hx : 0<x) (hb : 3≤b) (ht : TieContact p v l) :
    TieModContact (p*x) v b := by
  classical
  let f := fun i=>if hi : i∈l then Classical.choose (h.unique hi) else 1
  have hf : ∀ i∈l, TieModActive p x (Nat.factorial b) (f i) ∧ f i∣i ∧
      ∀ j∈l, j≠i → ¬f i∣j := by
    intro i hi
    rw [show f i=Classical.choose (h.unique hi) from dif_pos hi]
    exact Classical.choose_spec (h.unique hi)
  refine ⟨p,x,l,f,rfl,hp,ht,fun i hi=>⟨h.deleted i hi,(hf i hi).2.1⟩,?_⟩
  intro i hi j hj he
  obtain ⟨r,hr,hr',hv⟩ := h.deleted i hi
  obtain ⟨s,hs,_,hu⟩ := h.deleted j hj
  have hh := hp.2 _ ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,hv⟩ _⟩
  obtain ⟨ha,h₁,h₂⟩ := hf _ hi
  have h₃ := h₂ _ hj he.symm
  have h₄ : 1<f i := Nat.lt_of_le_of_ne ha.1 (fun he=>h₃
    (by rw [←he];exact Nat.one_dvd _))
  refine ⟨ha.contributes hp.1.large (by omega) hv h₁ hb h₄,h₃,
    fun hd=>h₃ (Nat.dvd_trans hd (hf j hj).2.1),?_⟩
  rw [show x/j=s by rw [hu,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*j))]]
  exact fun _ ht=>tie_full_power hs hu ha.2.2.1 h₃ ht

theorem tie_mod_contact_uniform (b c k : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → TieModContact d v b := by
  let j := (Nat.factorial b).log2+1
  obtain ⟨w,hw⟩ := ratio_four_uniform c k
  obtain ⟨t,ht⟩ := tie_gap_uniform (c*Nat.factorial b) (k+j)
  refine ⟨w+t+2,?_⟩
  intro n d u v h hd hu hv hn hc
  have hs := hw n d u v h (by omega) hu hv hn hc
  have hr := ht n d h (by omega)
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (by omega : 1<d)
  have hp' := hp.1.large
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have h₁ := tie_chain_power hx (Nat.le_of_lt (Nat.lt_log2_self (n:=Nat.factorial b)))
  have h₂ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x (by omega : 0<p)) j
  have h₃ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  have h₄ := Nat.mul_le_mul_left (c*(p*x)^k) h₃
  rw [show c*(p*x)^k*(Nat.factorial b*(p*x)^j)=c*Nat.factorial b*(p*x)^(k+j)
    by rw [Nat.pow_add (p*x) k j];ac_rfl] at h₄
  obtain ⟨l,hl⟩ := tie_mod_minimal_exists hx p (Nat.factorial b)

  exact hl.trace hp hx hb (hl.contact hp hx hs hu hv hn h (hr.weaken h₄)
    (Nat.factorial_pos _) hc)

theorem tie_mod_contact_descent (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q x, Peak p q x → w≤x → ¬Nat.Prime x →
      (test p q x).oneSided (a (x-1)+2) →
      a (x-1)<2*(slots p q x+1) → ¬TieModContact x (x-1) b →
      FailedComposite p q x ∧ Earlier (p*q*x) := by
  obtain ⟨w,hw⟩ := tie_mod_contact_uniform b 1 0 hb
  refine ⟨w+27,?_⟩
  intro p q x h hx hc hs hh he
  have hn := Nat.le_mul_of_pos_left x (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht := h.modulus_square_high (by omega) hs hf hh
  apply he
  apply hw _ x (x-1) (x-1) h.before (by omega) (by omega) (by omega) (by omega)
  simpa [Nat.pow_two] using ht

end A211384Rounding
#print axioms A211384Rounding.TieModMinimal.trace
#print axioms A211384Rounding.tie_mod_contact_uniform
#print axioms A211384Rounding.tie_mod_contact_descent
