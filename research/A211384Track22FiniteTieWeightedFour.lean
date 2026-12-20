import A211384Track22FiniteTieWeightedTriple

/-!
# A second weighted interval needs four prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_four (h : Prior n)
    (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n) (hl : u<n)
    (hw : TiePaid n d x) (hu : a u*a v<Q 2 (15*x)*(6*d^2)*modulus d) : SmallFour d := by
  have hi := hw.2.2
  by_contra ho
  by_cases hh : ThreeDistinct d
  · obtain ⟨p,q,r,y,hp,hq,hr,ha,hb,hy,hc,rfl⟩ := three_without_four (by omega) hh ho
    exact Nat.not_lt_of_ge (h.tie_weight_triple hp hq hr ha hb hy hc hd he hn hl hw) hu
  rcases one_or_two (by omega : 1<d) with ⟨p,y,hp,hy,rfl,hc⟩|⟨p,q,y,hp,hq,ha,hy,rfl⟩
  · have hh' := Nat.mul_le_mul_right y hp.large
    have hv := hw.1.1 v (by omega) hn
    rw [←pitch hp.large hy,modulus_repeated hp hy hc,Nat.one_mul] at hu
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul hv (term_mono
      (by omega : y≤u))) (Nat.le_of_eq (Nat.mul_comm ..))) hu
  exact Nat.not_lt_of_ge (hw.pair hp hq ha hy hh hd he hn) hu

theorem TiePaid.mono (h : TiePaid n d x) (he : d=b) : TiePaid n b x := by
  rwa [←he]

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_four
#print axioms A211384Rounding.TiePaid.mono
