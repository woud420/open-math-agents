import A211384Track22FiniteRatioOnce

/-!
# An increase that survives polynomial weights requires four odd prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem RatioPay.weaken (h : RatioPay n d b) (hc : c≤b) : RatioPay n d c :=
  ⟨fun v hv hn=>Nat.le_trans hc (h.1 v hv hn),fun v y hy hv hn=>
    Nat.le_trans (Nat.mul_le_mul_right _ hc) (h.2 v y hy hv hn)⟩

def OddObstruction (n d b : Nat) :=
  ∃ j u v, d≤6*j ∧ j≤d ∧ j≤2*u ∧ 5*j≤6*v ∧ v<n ∧ SpanOdd j ∧
    a u*a v<b*j*modulus j

theorem Prior.ratio_obstruction (h : Prior n) (hi : 1<d) (hd : d≤2*u) (he : 5*d≤6*v)
    (hn : v<n) (hu : a u*a v<b*modulus d)
    (hw : ∀ j, d≤6*j → j≤d → RatioPay n j (6*b*j)) : OddObstruction n d b := by
  have hh := hw d (by omega) (Nat.le_refl _)
  have hb := Nat.le_mul_of_pos_right (6*b) (by omega : 0<d)
  have ha := hh.weaken (by omega : b≤6*b*d)
  rcases h.ratio_span hi hd he hn ha hu with ho|⟨x,rfl,hx,hc,_⟩
  · exact ⟨d,u,v,by omega,Nat.le_refl _,hd,he,hn,ho,Nat.lt_of_lt_of_le hu
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))⟩
  have hp := ratio_tiny hx (hh.weaken hb) (by omega)
  obtain ⟨j,hj,hj',ho,hj''⟩ := h.ratio_deeper hx hc hd he hn hu hp
    (fun j hj hj'=> (hw j (by omega) (by omega)).weaken (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨j,21*x,35*x,by omega,by omega,by omega,by omega,by omega,ho,hj''⟩

theorem ratio_obstruction_uniform (b k : Nat) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<b*d^k*modulus d → OddObstruction n d (b*d^k) := by
  obtain ⟨w,hw⟩ := ratio_pay_uniform (6*b*6^k) (k+1)
  refine ⟨6*w+2,?_⟩
  intro n d u v h hi hd he hn hu
  refine h.ratio_obstruction (by omega) hd he hn hu ?_
  intro j hj hj'
  apply (hw n j h (by omega)).weaken
  have hp := Nat.pow_le_pow_left hj k
  rw [Nat.mul_pow] at hp
  rw [Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
  rw [Nat.mul_assoc (6*b) (6^k)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)

end A211384Rounding
#print axioms A211384Rounding.RatioPay.weaken
#print axioms A211384Rounding.Prior.ratio_obstruction
#print axioms A211384Rounding.ratio_obstruction_uniform
