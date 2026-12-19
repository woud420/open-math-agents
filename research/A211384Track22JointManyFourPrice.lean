import A211384Track22JointManyFourSpacing

/-!
# Three deletion charges force an absolute bound on the doubling maximum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat}

set_option exponentiation.threshold 130000

theorem FourDelete.high (h : FourDelete n b p A)
    (hx : Removed p A x) (hy : Removed p A y) (hz : Removed p A z)
    (hl : z<y) (hh : y<x) (hd : HighAt A d) (hp : 1000000100≤p.log2)
    (hm : Q p A≤b*(Q p x*(Q p y*Q p z))) : Q 2 d≤b^120000 := by
  have hs : [x,y,z].Pairwise (fun i j=>j<i) := by simp;omega
  have hr : ∀ i∈[x,y,z], Removed p A i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl) <;> assumption
  have hf : ∀ i∈manyRows p A [x,y,z], 1<i ∧ i≤A ∧ Q 2 i≤b := by
    intro i hi
    obtain ⟨hi',ht⟩ := h.limits (live_rows hr hi)
    exact ⟨by omega,ht⟩
  obtain ⟨k,hk,h₁,h₂⟩ := layout_block hp
  have hp' := h.large
  have hh' := Nat.le_mul_of_pos_left A (by omega : 0<p)
  have hn := h.low.2.1
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2)
    (Nat.lt_trans Nat.zero_lt_one h.low.1)) h.low.2.2
  have ha := four_short_make h.before (by omega) hd (by omega) h₂ (by omega)
    (h.limits (.inr (.inl hz))).1 (Nat.le_of_lt hl) (Nat.le_of_lt hh)
    (Nat.le_of_lt (h.left hx)) (h.spacing hs hr) hf
  obtain ⟨l,ht,hf,he⟩ := ha.total
  exact h.before.layout_max hd hf ht hk h₁ hn hb
    (Nat.le_trans hm (Nat.mul_le_mul_left _ he))

theorem four_delete_spare (hq : Factor A q) (hr : Factor A r) (hs : Factor A s)
    (h₁ : p<q) (h₂ : q<r) (h₃ : r<s) (i j : Nat) :
    ∃ t, Factor A t ∧ t≠p ∧ t≠i ∧ t≠j := by
  by_cases hv : q≠i ∧ q≠j
  · exact ⟨q,hq,by omega,hv⟩
  by_cases hw : r≠i ∧ r≠j
  · exact ⟨r,hr,by omega,hw⟩
  exact ⟨s,hs,by omega,by omega,by omega⟩

theorem four_delete_cost (h : OddBand n b (p*(q*(r*(s*x)))))
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hf : FourSupport p q r s (p*(q*(r*(s*x)))))
    (h₁ : p<q) (h₂ : q<r) (h₃ : r<s) (hd : HighAt (q*(r*(s*x))) d)
    (hu : 1000000100≤p.log2) (hl : DivSpread (p*(q*(r*(s*x)))))
    (hm : a (p*(q*(r*(s*x))))≤b*modulus (p*(q*(r*(s*x))))) : Q 2 d≤b^120000 := by
  have hv := Nat.lt_trans Nat.zero_lt_one h.low.1
  have ha := Nat.pos_of_mul_pos_left hv
  have hx := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left ha))
  have hw : 10^10≤p := by
    have hh := Nat.log2_self_le (by have := hp.large;omega : p≠0)
    exact Nat.le_trans (by decide : 10^10≤2^34)
      (Nat.le_trans (Nat.pow_le_pow_of_le (by decide) (by omega)) hh)
  have he : FourSupport p q r s x := by
    intro i hi hh
    exact hf i hi (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hh _) _) _) _)
  have h₄ : FourDelete n b p (q*(r*(s*x))) :=
    ⟨h,hw,fun i hi=>by have := hf i hi.prime hi.dvd;omega,
      four_delete_spare ⟨hq,Nat.dvd_mul_right ..⟩
        ⟨hr,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _⟩
        ⟨hs,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _) _⟩
        h₁ h₂ h₃,hl⟩
  apply h₄.high (x:=r*(s*x)) (y:=q*(s*x)) (z:=q*(r*x))
    ⟨q,hq,by omega,rfl⟩ ⟨r,hr,by omega,by ac_rfl⟩ ⟨s,hs,by omega,by ac_rfl⟩ _ _ hd hu
    (four_list_upper hp hq hr hs hx he h₁ h₂ h₃ hm)
  · exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h₃ hx) (by omega)
  exact Nat.mul_lt_mul_of_pos_right h₂ (Nat.mul_pos (by omega) hx)

end A211384Rounding
#print axioms A211384Rounding.FourDelete.high
#print axioms A211384Rounding.four_delete_spare
#print axioms A211384Rounding.four_delete_cost
