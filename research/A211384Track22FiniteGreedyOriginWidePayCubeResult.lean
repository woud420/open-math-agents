import A211384Track22FiniteGreedyOriginWidePayCubeDepth

/-!
# Exponential multiplicity and a common antichain at every intermediate size
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}
theorem Peak.origin_pay_cube (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hz' : p<z) (ha : 24*(i*i)≤p) (hi : 0< i)
    (hr : ∀ r∈K,1<r ∧ 3*d≤p*r ∧ r<d)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hd : (∏ r∈K,r)∣d) (hl : p≤d) (hv : d∣z)
    (hj : 1<K.card) (hb : 0<b) (hw : 0<w)
    (hc : a (z-1)*w^((p*p).log2+1)*b≤a (z-1)^i)
    (hm : (residual (Q d (p*p*(z/d))) b).primeFactors.card≤1) :
    ∃ t∈(residual (Q d (p*p*(z/d))) b).primeFactors,
      ∃ e f,0<e ∧ w<t^e ∧
      OriginCubeMap K (p*p*z) z (p*p*(z/d)) (t^e) f ∧
      2^K.card-2≤(originPaySet (p*p*z) z w (p*p*(z/d))).card ∧
      (t^e)^(2^K.card-2-(K.card-1))∣originDebt (p*p*z)/originDebt (p*p*(z/d)) ∧
      ∀ j,0<j → j<K.card → ∀ m,m<K.card.choose j →
        OriginHeightCommon (p*p*z) (p*p*(z/d)) z m (t^e) := by
  have hp := h.pair.left.large
  have hn : 0<p*p*z := by positivity
  have o := h.origin_pay_face hz hs hf hh hz' ha hi hr he hd hl hv
  have h₁ : p*p*z/(p*p*(z/d))=d := by
    have hx : 0<p*p*(z/d) := Nat.zero_lt_of_lt o.large
    have h₂ : p*p*z=d*(p*p*(z/d)) := by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hv]
    rw [h₂,Nat.mul_div_cancel _ hx]
  have hm' : (residual (Q (p*p*z/(p*p*(z/d))) (p*p*(z/d))) b).primeFactors.card≤1 := by
    rw [h₁];exact hm
  obtain ⟨t,ht,e,f,he,hw',hg⟩ := o.cube_build h.before hn h.base
    (origin_tall_depth (by omega) (by omega)) hj hb hw hc hm'
  rw [h₁] at ht
  have h₂ := Nat.mul_dvd_mul_left (p*p) (Nat.div_dvd_of_dvd hv)
  exact ⟨t,ht,e,f,he,hw',hg,hg.total hw' (by omega),
    hg.debt hn h₂ (by omega),fun _ h₃ h₄ _ h₅=>hg.level h₃ h₄ h₅⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_pay_cube
