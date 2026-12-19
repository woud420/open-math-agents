import A211384Track22FiveNine

/-!
# A certificate for simultaneous comparison at nine divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E s : Nat}

theorem FiveRules.certificate (h : FiveRules n b y t)
    (hf : FiveFactors y p q r s u)
    (ha : y=p*A) (hb : y=q*B) (hc : y=r*C) (hd : y=s*D) (he : y=u*E)
    (h₁ : p∣B) (h₂ : p∣C) (h₃ : p∣D) (h₄ : p∣E)
    (h₅ : ∀ i∈nineList p A B C D E, ThreeDistinct i) :
    FiveLayout b p A B C D E := by
  have hy := h.low.1
  have hh := nine_distinct hf (by omega) ha hb hc hd he h₁ h₂ h₃ h₄
  obtain ⟨hp,hq,hr,hs,hu⟩ := hf.primes
  obtain ⟨hi,hj,hk,hl⟩ := hf.order
  have h₀ := hp.large
  have H (i j : Nat) (hij : y=i*j) (hv : p≤i) (hw : IsPrime i) :
      (ThreeDistinct j → Anchor y j ∧ j≤A) ∧
      (p∣j → ThreeDistinct (j/p) → Anchor y (j/p) ∧ j/p≤A) := by
    have hA : j≤A := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right j hv)
      (Nat.le_of_eq (hij.symm.trans ha))) (by omega)
    refine ⟨fun hx => ⟨⟨hx,i,hw.large,no_three_prime hw,hij⟩,hA⟩,?_⟩
    intro hj' hx
    have ht := Nat.le_mul_of_pos_right p (by omega : 0<i)
    exact ⟨⟨hx,p*i,by omega,no_three_pair hp hw,
      by rw [hij,Nat.mul_comm p i,Nat.mul_assoc,Nat.mul_div_cancel' hj']⟩,
      Nat.le_trans (Nat.div_le_self _ _) hA⟩
  have H' : ∀ i∈nineList p A B C D E, Anchor y i ∧ i≤A := by
    intro i hv
    have hx := h₅ i hv
    simp only [nineList,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (H _ _ ha (by omega) hp).1 hx
    · exact (H _ _ hb (by omega) hq).1 hx
    · exact (H _ _ hc (by omega) hr).1 hx
    · exact (H _ _ hd (by omega) hs).1 hx
    · exact (H _ _ he (by omega) hu).1 hx
    · exact (H _ _ hb (by omega) hq).2 h₁ hx
    · exact (H _ _ hc (by omega) hr).2 h₂ hx
    · exact (H _ _ hd (by omega) hs).2 h₃ hx
    exact (H _ _ he (by omega) hu).2 h₄ hx
  have hx := fun i hv => (H' i hv).1
  refine ⟨h.spaced hh hx,?_,?_,fun hp => h.choose_four hp hh H' ?_⟩
  · intro i hv
    exact ⟨((hx i hv).size hy).1,(H' i hv).2,((hx i hv).base h).2.2⟩
  · intro ht
    have hv : y%3=1 := by have := h.one;omega
    rw [ha,Nat.mul_mod p A,ht,Nat.one_mul,Nat.mod_mod] at hv
    have hi' : A∈nineList p A B C D E := List.mem_cons_self ..
    have hj' := h.expand (s:=[A]) hh (by simp) hx (by simpa using And.intro hi' hv)
    exact ⟨hj',((hx _ hi').third h hv).2.2.2⟩
  simp only [List.forall_mem_cons]
  exact ⟨h₁,h₂,h₃,h₄,by simp⟩

end A211384Rounding
#print axioms A211384Rounding.FiveRules.certificate
