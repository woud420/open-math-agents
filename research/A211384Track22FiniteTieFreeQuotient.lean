import A211384Track22FiniteTieFreeTriple

/-!
# Removing any polynomial charge leaves at least three distinct primes in the quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.unique (h : TieLeast p d) (h' : TieLeast q d) (hp : p∣d) (hq : q∣d) :
    p=q := Nat.le_antisymm (h.2 q ⟨h'.1,hq⟩) (h'.2 p ⟨h.1,hp⟩)

theorem TieFresh.triple (h : TieFresh (p*x) b c) (hp : TieLeast p (p*x)) (hx : 0<x) :
    ThreeDistinct (residual (K p x) c) := by
  have hp' := hp.1.large
  obtain ⟨q,y,l,f,t,he,hq,⟨d,hd,i,hi,j,hj,h₁,h₂,_⟩,hh,hs⟩ := h
  have := hp.unique hq (Nat.dvd_mul_right ..) ⟨y,he⟩
  subst q
  have := Nat.mul_left_cancel (by omega : 0<p) he
  subst y
  have ht : ∀ i∈l, IsPrime (t i) ∧ t i∣residual (K p x) c := by
    intro i hi
    obtain ⟨hv,hu,hr,_,_,hg,_⟩ := hh i hi
    have hi' := Nat.pos_of_dvd_of_pos hv.dvd hx
    have hf := Nat.pos_of_dvd_of_pos hu hi'
    have hf' := Nat.dvd_trans hu hv.dvd
    have hf'' := Nat.lt_of_le_of_lt (Nat.le_of_dvd hi' hu) (hv.lt hx)
    have hm := tie_at_K hp' hx hf hf'' hf'
    have hk := pitch_pos hp' hx
    exact ⟨hr,Nat.dvd_trans hg ((residual_spec (tie_at_pos (by omega) hf)).mpr
      (Nat.dvd_trans hm ((residual_spec hk).mp (Nat.dvd_refl _))))⟩
  exact ⟨t d,t i,t j,(ht d hd).1,(ht i hi).1,(ht j hj).1,
    (hs d hd i hi (by omega)).2.2.2.1,(hs d hd j hj (by omega)).2.2.2.1,
    (hs i hi j hj (by omega)).2.2.2.1,(ht d hd).2,(ht i hi).2,(ht j hj).2⟩

theorem tie_fresh_quotient (c k m : Nat) :
    ∃ w, ∀ n p x u v j, Prior n → TieLeast p (p*x) → w≤p*x → p*x≤2*u →
      5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^k*modulus (p*x) →
      0<j → j≤(p*x)^m → ThreeDistinct (residual (K p x) j) := by
  obtain ⟨w,hw⟩ := tie_fresh_uniform 3 c k m (by decide)
  refine ⟨w+1,?_⟩
  intro n p x u v j h hp hd hu hv hn hc hj hj'
  exact (hw n _ u v j h (by omega) hu hv hn hc hj hj').triple hp
    (Nat.pos_of_mul_pos_left (by omega : 0<p*x))

end A211384Rounding
#print axioms A211384Rounding.TieLeast.unique
#print axioms A211384Rounding.TieFresh.triple
#print axioms A211384Rounding.tie_fresh_quotient
