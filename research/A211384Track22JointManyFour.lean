import A211384Track22JointManyLeast
import A211384Track22JointManyRestData

/-!
# A direct logarithmic budget for three deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H B C D : Nat}

def fourWidth (x y z B C D : Nat) :=
  4307*(B.log2-x.log2)+2703*(C.log2-y.log2)+2038*(D.log2-z.log2)

structure FourShort (A H p x y z B C D k : Nat) : Prop where
  big : 10^10≤z
  order : z≤y ∧ y≤x ∧ D≤C ∧ C≤B ∧ B≤A
  factors : B=p*x ∧ C=p*y ∧ D=p*z
  hl : 0<p
  positive : 0<H
  limit : fourWidth x y z B C D ≤ 10000*(9995*k)
  segment : ∀ i u v, 10^10≤u → u≤v → v≤A →
    i≤fiveHits v [B,C,D,x,y,z] → 1≤i → i≤5 →
    ∃ f, FiveBill A H u v f 1 ∧ 10000*f≤fiveRate (i+1)*(v.log2-u.log2)

theorem four_short_make (hn : Prior n) (hh : 2*A<n) (hd : HighAt A d)
    (hp : 0<p) (hu : p<2^(10000*(k+1)+100)) (hk : 100≤k)
    (hx : 10^10≤z) (hy : z≤y) (hz : y≤x) (ht : p*x≤A)
    (hs : FiveSpaced [A,p*x,p*y,p*z,x,y,z])
    (hf : ∀ i∈[A,p*x,p*y,p*z,x,y,z], 1<i ∧ i≤A ∧ Q 2 i≤b) :
    FourShort A (b^12*Q 2 d) p x y z (p*x) (p*y) (p*z) k := by
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by have := (hf A (by simp)).1;omega : 0<A))
    (hf A (by simp)).2.2
  refine ⟨hx,⟨hy,hz,Nat.mul_le_mul_left _ hy,Nat.mul_le_mul_left _ hz,ht⟩,⟨rfl,rfl,rfl⟩,hp,
    Nat.mul_pos (Nat.pow_pos hb) (q_pos (by decide) (by have := hd.large;omega)),?_,?_⟩
  · have hl (i : Nat) (hi : 0<i) : (p*i).log2≤i.log2+10000*k+10101 := by
      have := five_log_prod (x:=p*i) (by rw [Nat.mul_div_cancel_left _ hp];exact hi)
        (Nat.dvd_mul_right ..) hu
      rwa [Nat.mul_div_cancel_left _ hp] at this
    have := hl x (by omega)
    have := hl y (by omega)
    have := hl z (by omega)
    unfold fourWidth
    omega
  intro i u v hu' hv ha hi hi' hi''
  have he : i+1≤fiveHits v [A,p*x,p*y,p*z,x,y,z] := by
    rw [five_hits_head (by omega : v≤4*A)]
    exact Nat.succ_le_succ hi
  exact (hn.five_table hh hb hd).interval (by omega) hv (by omega) ha (hs.hits he hf)
    (by omega) (by omega)

theorem four_bill {f g : Nat} (hb : FiveBill A H x B f g)
    (hx : 0<x) (he : B=p*x) : FiveCharge A H (Q p x) f g := by
  obtain ⟨l,hl,hk,hv⟩ := hb
  refine ⟨l,hl,hk,Nat.le_of_mul_le_mul_right ?_ (positive hx)⟩
  rw [quot,←he]
  exact hv

theorem FourShort.finish {f₁ f₂ f₃ g₁ g₂ g₃ : Nat}
    (h : FourShort A H p x y z B C D k)
    (h₁ : FiveBill A H x B f₁ g₁) (h₂ : FiveBill A H y C f₂ g₂)
    (h₃ : FiveBill A H z D f₃ g₃)
    (hl : g₁+(g₂+g₃)≤32)
    (hf : 10000*(f₁+(f₂+f₃))≤fourWidth x y z B C D) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  have hf' := h.limit
  have hh := h.big
  obtain ⟨_,_,_,_,_⟩ := h.order
  obtain ⟨hb,hc,hd⟩ := h.factors
  exact ((four_bill h₁ (by omega) hb).combine ((four_bill h₂ (by omega) hc).combine
    (four_bill h₃ (by omega) hd))).cap h.positive (by omega) hl

end A211384Rounding
#print axioms A211384Rounding.four_short_make
#print axioms A211384Rounding.four_bill
#print axioms A211384Rounding.FourShort.finish
