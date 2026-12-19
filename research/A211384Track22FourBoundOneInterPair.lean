import A211384Track22FourBoundOneInterRate

/-!
# The price of two consecutive initial exceptional deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleInter.asym (f : SingleInter n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (hp : 41≤p) (ht : t≤d)
    (he : (p*d)%3≠1) (hf : (p*y)%3=1) :
    halfQ d*halfQ (p*d)*halfQ (p*z)≤b^5*halfQ (p*y) := by
  have hv := f.space hz hy h₂ (by omega)
  have hv' := f.space hd hz h₁ ht
  have h₃ := Nat.mul_le_mul_left p (show 6*z+1≤y from hv)
  have h₄ := Nat.mul_le_mul_left p (show 6*d+1≤z from hv')
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at h₃ h₄
  have h₅ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have := f.large
  obtain ⟨_,hc,_⟩ := f.part_pair hz.dvd (by omega)
  obtain ⟨_,hg,hn⟩ := f.part_pair hy.dvd (by omega)
  have hd' := Nat.dvd_mul_left_of_dvd hd.dvd p
  have he₀ : d%3=1 := by
    have := f.trial.unit hd'
    rw [Nat.mul_mod,f.res] at he
    omega
  have hu := f.trial.third hd' (by omega)
    (Nat.lt_trans (hd.lt f.pos) (lt_index f.prime.large f.pos)) he₀
  exact f.before.inter_mixed (by omega) (by omega : d=3*((d-1)/3)+1) h₅ (by omega)
    (by omega : p*y=3*((p*y-1)/3)+1) hn hu hc
    (f.third hy (by omega) hf) hg (by omega)
    (fun _ hi hl=>f.room hd hz hy h₁ h₂ hp ht hi hl)

theorem SingleInter.push (f : SingleInter n b p A t)
    (hd : Removed p A d) (ht : t≤d) (hi : 2*i+100≤p*d) (h₀ : 10000≤i) :
    halfQ i≤b*halfQ (p*d) := by
  have := f.large
  obtain ⟨_,hc,hn⟩ := f.part_pair hd.dvd (by omega)
  obtain ⟨j,hj,ho,ha,hb⟩ := odd_above (by omega : 0<(i+1)/2) (by omega : 0<(p*d+1)/2)
  exact f.before.fo_compress (by omega : 1<(i+1)/2) (by decide : 0<2) hj
    (.inr ho) ha (by omega) (by omega : p*d≤2*((p*d+1)/2)) hn hc

theorem SingleInter.pair (f : SingleInter n b p A t) (g : OmniRate p k j m) (hs : k+j+2≤m)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (ht : t≤d) (he : (p*d)%3≠1) (hf : (p*y)%3=1) :
    halfQ d*Q p d*Q p z*Q p y≤b^(14*m)*halfQ (p*y)^m := by
  have h₀ := g.lower
  have hv := f.space hd hz h₁ ht
  have ha := Nat.mul_le_mul_right d h₀
  have h₃ := Nat.mul_le_mul_left p (show 6*d+1≤z from hv)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at h₃
  have := f.large
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have h₄ := Nat.mul_le_mul_right (halfQ (p*z))
    (f.push (i:=p*d) hz (by omega) (by omega) (by omega))
  rw [Nat.mul_assoc,←Nat.pow_two] at h₄
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul_left _ (f.step hz hy h₂ (by omega) hf))
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at h₅
  have h₆ := Nat.pow_le_pow_left h₅ j
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul] at h₆
  have h₇ := Nat.mul_le_mul (f.asym hd hz hy h₁ h₂ h₀ ht he hf) h₆
  have h₈ := Nat.mul_le_mul h₇ (Nat.le_refl (halfQ (p*y)^(k+1)))
  rw [Nat.mul_mul_mul_comm (b^5),←Nat.pow_succ' (m:=halfQ (p*y)),
    ←Nat.pow_add, Nat.mul_assoc (b^(5+3*j)),←Nat.pow_add] at h₈
  have h₉ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (halfQ d))
    (f.bill g hd ht).1) (f.bill g hz (by omega)).1) ((f.bill g hy (by omega)).2 hf)
  apply Nat.le_trans h₉
  rw [Nat.pow_succ' (m:=halfQ (p*d)),Nat.pow_succ' (m:=halfQ (p*z))]
  have h₁₀ : 0<halfQ (p*y) := q_pos (by decide) (by
    have := Nat.le_mul_of_pos_left y (by omega : 0<p);omega)
  apply Nat.le_trans (m:=b^(2*m)*b^(2*m)*b^(2*m)*(halfQ d*halfQ (p*d)*halfQ (p*z)*
      (halfQ (p*d)^j*halfQ (p*z)^j)*halfQ (p*y)^(k+1))) (Nat.le_of_eq (by ac_rfl))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₈)
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) (Nat.pow_le_pow_right h₁₀ (by omega))

end A211384Rounding
#print axioms A211384Rounding.SingleInter.asym
#print axioms A211384Rounding.SingleInter.push
#print axioms A211384Rounding.SingleInter.pair
