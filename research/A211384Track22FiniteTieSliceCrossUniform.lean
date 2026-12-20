import A211384Track22FiniteTieSliceCrossBoth

/-!
# Three incomparable smooth divisor steps for every polynomially weighted earlier modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieModMinimal.unrestricted (h : TieModMinimal p x b l) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hw : 5*(p*x)≤6*w)
    (hn : w<n) (hh : Prior n) (hg : TieGap n (p*x) (c*b^(x.log2+1)))
    (hb : 0<b) (hc : a u*a w<c*modulus (p*x)) :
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
  have h₃ : ∀ i∈l, ∀ j∈l, j< i → i<p*j → a x*(Q p i*(Q p j*a j))≤a u*a w := by
    intro i hi j hj hv _
    exact hh.tie_pair_both hp hx (h.deleted i hi) (h.deleted j hj) hv hu hw hn
  have h₄ := hg.both hh hp.1 hn hw' (fun d hd=>⟨(ht d hd).1,(ht d hd).2.2⟩)
    ho h₂ h₁ h₃ (by omega)
  have h₅ := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ (h.pay hp.1 hx hb))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₄) h₅

theorem tie_three_uniform (b c k : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → TieModTriple d b := by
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

  exact hl.triple hp hx hb (hl.unrestricted hp hx hs hu hv hn h (hr.weaken h₄)
    (Nat.factorial_pos _) hc)

end A211384Rounding
#print axioms A211384Rounding.TieModMinimal.unrestricted
#print axioms A211384Rounding.tie_three_uniform
