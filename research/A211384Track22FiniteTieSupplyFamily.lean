import A211384Track22FiniteTieSupplyFresh

/-!
# A family of pairwise coprime private contributions to one quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TiePrivate.coprime (h : TiePrivate p x b k l i y u)
    (hg : TiePrivate p x b k l j z v) (hp : 0<p) (hi : i∈l) (hj : j∈l)
    (hne : i≠j) : Nat.Coprime u v := by
  have hy := h.1.1.1
  have hz := hg.1.1.1
  have ht : u∣residual (a (p*y)) (a (p*z)) := by
    have hh := positive (Nat.mul_pos hp (by omega : 0<y))
    apply Nat.dvd_trans (h.2.2.2.2.2 j hj hne.symm).2.1
    exact (residual_spec hh).mpr (Nat.dvd_trans ((residual_spec hh).mp (Nat.dvd_refl _))
      (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left p hg.2.1))))
  have hu : v∣residual (a (p*z)) (a (p*y)) := by
    have hh := positive (Nat.mul_pos hp (by omega : 0<z))
    apply Nat.dvd_trans (hg.2.2.2.2.2 i hi hne).2.1
    exact (residual_spec hh).mpr (Nat.dvd_trans ((residual_spec hh).mp (Nat.dvd_refl _))
      (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left p h.2.1))))
  have hc : Nat.Coprime (residual (a (p*y)) (a (p*z))) (residual (a (p*z)) (a (p*y))) := by
    unfold residual
    rw [Nat.gcd_comm (a (p*z))]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _
      (positive (Nat.mul_pos hp (by omega : 0<y))))
  exact coprime_sub ht (coprime_sub hu hc.symm).symm

def TiePrivateTriple (p x b k : Nat) :=
  ∃ (l : List Nat) (f e : Nat → Nat), 3≤l.length ∧ l.Pairwise (· > ·) ∧
    (∀ i∈l, Removed p x i ∧ TiePrivate p x b k l i (f i) (e i)) ∧
    ∀ i∈l, ∀ j∈l, i≠j → ¬f i∣f j ∧ Nat.Coprime (e i) (e j)

theorem TieSupplyMin.private_family (h : TieSupplyMin p x d (b^w) l)
    (hp : TieLeast p (p*x)) (hx : 1<x) (hb : 0<b) (hw : x≤w^(k+1))
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (hd : tieBudget p x (k+1) 8*a x∣d) (hc : 0<d)
    (hh : ∀ i∈l, b^w*tieOmit p d l i<tieFund p d l) (ht : 3≤l.length) :
    TiePrivateTriple p x b k := by
  have he : ∀ i, ∃ z : Nat × Nat, i∈l → TiePrivate p x b k l i z.1 z.2 := by
    intro i
    by_cases hi : i∈l
    · obtain ⟨j,e,hj⟩ := h.private_row hp hx hi hb hw hg hd hc (hh _ hi)
      exact ⟨(j,e),fun _=>hj⟩
    exact ⟨(0,0),fun hi'=>False.elim (hi hi')⟩
  choose g hg using he
  refine ⟨l,fun i=>(g i).1,fun i=>(g i).2,ht,h.1,fun i hi=>⟨h.2.1 _ hi,hg _ hi⟩,?_⟩
  intro i hi j hj hn
  exact ⟨fun hd'=>((hg i hi).2.2.2.2.2 j hj hn.symm).1 (Nat.dvd_trans hd' (hg j hj).2.1),
    (hg i hi).coprime (hg j hj) (by have := hp.1.large;omega) hi hj hn⟩

end A211384Rounding
#print axioms A211384Rounding.TiePrivate.coprime
#print axioms A211384Rounding.TieSupplyMin.private_family
