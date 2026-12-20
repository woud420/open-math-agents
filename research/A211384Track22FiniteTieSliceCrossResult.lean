import A211384Track22FiniteTieSliceCrossShift

/-!
# A triple of active deletions at any square obstruction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieModMinimal.third (h : TieModMinimal p x b l) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hw : 5*(p*x)≤6*w)
    (hn : w<n) (hh : Prior n) (hg : TieGap n (p*x) (c*b^(x.log2+1)))
    (hb : 0<b) (hc : a u*a w<c*modulus (p*x))
    (hf : p*x-1≤w ∨ p=2) :
    TieThird p l := by
  have hp' := hp.1.large
  have hv := Nat.mul_le_mul_right x hp'
  have hw' : p*x≤w^6 := by
    have ht := Nat.mul_le_mul_left w (by omega : 2≤w)
    have hk := Nat.pow_le_pow_right (by omega : 0<w) (by decide : 2≤6)
    rw [Nat.pow_two] at hk
    omega
  by_contra! he
  have ho := tie_remove_order hx h.sorted h.deleted
  have ht := fun d hd=>hp.fit hs hx (h.deleted d hd) hw
  have h₁ : ∀ i∈l, p*i≤w := fun d hd=>(ht d hd).2.1
  have h₂ : TieSparse p l := fun d hd i hi j hj hv hu hh=>
    Nat.le_of_not_lt (fun he'=>he ⟨d,hd,i,hi,j,hj,hv,hu,hh,he'⟩)
  have h₃ : ∀ i∈l, ∀ j∈l, j< i → i<p*j → Q p i*(Q p j*a j)≤a w := by
    intro i hi j hj hv hu
    apply hh.tie_pair_top hp.1 hx (h.deleted i hi) (h.deleted j hj) hv hw hn
    by_cases hc : p=2
    · exact .inl hc
    right
    obtain ⟨r,hr,hr',hh⟩ := h.deleted i hi
    have hl := hp.2 _ ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,hh⟩ _⟩
    have hk := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega : p<r)
      (Nat.pos_of_mul_pos_left (by omega : 0<r*i))) (by omega : 0<p)
    rw [←hh] at hk
    omega
  have h₄ := hg.top_shift hh hp.1 hn hw' (fun d hd=>⟨(ht d hd).1,(ht d hd).2.2⟩) ho h₂ h₁ h₃
  have h₅ := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ (h.pay hp.1 hx hb))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (term_mono (by omega : x≤u)) h₄)) h₅

def TieModTriple (d b : Nat) := ∃ (p x : Nat) (l : List Nat) (f : Nat → Nat),
  d=p*x ∧ TieLeast p d ∧ TieThird p l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TieModMinimal.triple {l : List Nat} (h : TieModMinimal p x (Nat.factorial b) l)
    (hp : TieLeast p (p*x)) (hx : 0<x) (hb : 3≤b) (ht : TieThird p l) :
    TieModTriple (p*x) b := by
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

end A211384Rounding
#print axioms A211384Rounding.TieModMinimal.third
#print axioms A211384Rounding.TieModMinimal.triple
