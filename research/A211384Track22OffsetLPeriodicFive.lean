import A211384Track22OffsetLPeriodicRough

/-!
# An odd shifted power forcing five large prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_power_chain (hx : 1<x) (i : Nat) :
    x-1∣x^i-1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha := Nat.pow_pos (by omega : 0<x) (n:=i)
    have hb := Nat.le_mul_of_pos_left x ha
    have hh := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih x) (Nat.dvd_refl (x-1))
    rw [Nat.sub_mul,Nat.one_mul] at hh
    rw [Nat.pow_succ,show x^i*x-1=x^i*x-x+(x-1) by omega]
    exact hh

theorem AboveTwo.offset_five_slots (hg : AboveTwo) (b t : Nat) :
    ∃ w, 1<w ∧ ∀ n x y, OddBand n b x → y∣x → 1<y → w∣y-1 →
      (∀ p, Factor y p → ¬p∣w) →
      ∃ l : List Nat, PrimesOver l t ∧ l.prod=y ∧ l.length=5 := by
  obtain ⟨u,hu⟩ := hg.four_back b
  obtain ⟨v,hv⟩ := hg.five_large b
  obtain ⟨d,hd⟩ := hg.two_power_bound b
  obtain ⟨m,hm,hh⟩ := offset_high_multiple (u+v+t)
  have := Nat.le_mul_of_pos_right m (Nat.pow_pos (by decide : 0<2) (n:=d))
  refine ⟨m*2^d,by omega,?_⟩
  intro n x y h he hy hw ho
  obtain ⟨l,hp,hl,_⟩ := short_factorization (by omega : 0<y)
  have hs : PrimesOver l (u+v+t) := by
    intro p hp'
    have hd' : p∣y := by
      rw [←hl,list_perm_product (List.perm_cons_erase hp'),List.prod_cons]
      exact Nat.dvd_mul_right ..
    have hp'' := hp p hp'
    exact ⟨hp'',Nat.le_of_not_lt fun hlt => ho p ⟨hp'',hd'⟩
      (Nat.dvd_mul_right_of_dvd (hh p hp''.large (Nat.le_of_lt hlt)) _)⟩
  have hr : l.prod∣x := by rwa [hl]
  have h₁ := (hv n x l h
    (fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩) hr).1
  refine ⟨l,(fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩),hl,?_⟩
  by_cases ht : l.length≤4
  · have h₂ := hu n x l h
      (fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩) hr (by omega) ht
    rw [hl] at h₂
    obtain ⟨_,hn,hc⟩ := h.part he hy
    have h₃ := hd n _ d h.before (by omega) (by omega) (Nat.le_trans h₂ hc)
      (Nat.dvd_trans (Nat.dvd_mul_left ..) hw)
    omega
  omega

theorem AboveTwo.offset_five_shift (hg : AboveTwo) (b t : Nat) :
    ∃ w, 1<w ∧ ∀ n p i k, Prior n → IsPrime p → w<p → 0<i → i*w≤k →
      2*(2^i*p^k)<n → Q 2 (2^i*p^k)≤b →
      ∃ j, 0<j ∧ j≤w ∧ OddBand n b ((2*p^j)^i-1) ∧
        ∃ l : List Nat, PrimesOver l t ∧ l.prod=2*p^j-1 ∧ l.length=5 := by
  obtain ⟨v,hv',hv⟩ := hg.offset_five_slots b t
  obtain ⟨u,hu⟩ := hg.low_previous b
  let w := 2*v*(u+1)
  have hw : 1<w ∧ v≤w ∧ u≤w := by
    have := Nat.le_mul_of_pos_right (2*v) (by omega : 0<u+1)
    have := Nat.le_mul_of_pos_left (u+1) (by omega : 0<2*v)
    unfold w
    omega
  refine ⟨w,hw.1,?_⟩
  intro n p i k h hp hl hi hk hn hc
  obtain ⟨j,hj,hj',he⟩ := offset_l_period hp hw.1 (fun he => by
    have := Nat.le_of_dvd (by omega : 0<w) he;omega)
  have h₁ : j*i≤k := Nat.le_trans (Nat.mul_le_mul_right _ hj') (by rw [Nat.mul_comm];exact hk)
  have ho := odd_prime_not_even hp (by omega)
  obtain ⟨h₂,h₃⟩ := offset_even_restrict h hp ho hi h₁ hn hc
  have hb := offset_rough_band h hp ho hi (Nat.mul_pos hj hi) (by omega) h₃
    (by omega : u≤p) (fun y => hu n y h)
  rw [Nat.pow_mul,←Nat.mul_pow] at hb
  have h₄ := Nat.one_lt_pow (by omega : j≠0) hp.large
  have h₅ := offset_power_chain (by omega : 1<2*p^j) i
  have h₆ : v∣p^j-1 := Nat.dvd_trans (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left v 2) (u+1)) he
  refine ⟨j,hj,hj',hb,hv n _ _ hb h₅ (by omega) ?_ ?_⟩
  · rw [show 2*p^j-1-1=2*(p^j-1) by omega]
    exact Nat.dvd_mul_left_of_dvd h₆ _
  exact fun r hr => offset_rough_factor hp.large hj h₆ hr.prime hr.dvd

end A211384Rounding
#print axioms A211384Rounding.offset_power_chain
#print axioms A211384Rounding.AboveTwo.offset_five_slots
#print axioms A211384Rounding.AboveTwo.offset_five_shift
