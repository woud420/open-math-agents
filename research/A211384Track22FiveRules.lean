import A211384Track22FiveOnly

/-!
# Predecessor quotients for proper divisors of an odd index with large prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure FiveRules (n b y t : Nat) extends OddBand n b y where
  large : 400000≤t
  over : AllOver t y
  one : y%15=1
  sparse : ∀ x z, t≤x → x+4≤z → z≤2*x → 2*z<n → Q 2 x≤b → Q 2 z≤b → False
  back : ∀ d, d∣y → 1<d → d<y → Q 2 (d-1)≤b

theorem AboveTwo.five_rules (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → y%15=1 → FiveRules n b y t := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.five_large b
  obtain ⟨w,hw⟩ := hg.four_back b
  refine ⟨400000+u+v+w,?_⟩
  intro n y h ht he
  refine ⟨h,by omega,ht,he,fun x z hx => hu n x z h.before (by omega),?_⟩
  intro d hd hd' hlt
  obtain ⟨i,hi⟩ := hd
  have hi' : 1<i := by
    by_cases hv : i≤1
    · have := Nat.mul_le_mul_left d hv
      rw [Nat.mul_one] at this
      omega
    omega
  obtain ⟨p,hp,hm⟩ := prime_factor hi'
  obtain ⟨l,hl,hl',_⟩ := short_factorization (by omega : 0<d)
  have hl'' : PrimesOver l (400000+u+v+w) := by
    intro r hr
    refine ⟨hl r hr,ht r ⟨hl r hr,Nat.dvd_trans ?_ ⟨i,hi⟩⟩⟩
    rw [←hl',list_perm_product (List.perm_cons_erase hr),List.prod_cons]
    exact Nat.dvd_mul_right ..
  have hh := ht p ⟨hp,by rw [hi];exact Nat.dvd_mul_left_of_dvd hm d⟩
  have ha : PrimesOver (p::l) v := List.forall_mem_cons.mpr ⟨⟨hp,by omega⟩,
    fun x hx => ⟨hl x hx,Nat.le_trans (by omega) (hl'' x hx).2⟩⟩
  have hf := (hv n y _ h ha (by rw [List.prod_cons,hl',Nat.mul_comm,hi];exact Nat.mul_dvd_mul_left _ hm)).1
  rw [List.length_cons] at hf
  have hb : PrimesOver l w := fun x hx => ⟨hl x hx,Nat.le_trans (by omega) (hl'' x hx).2⟩
  have hc := hw n y _ h hb (by rw [hl'];exact ⟨_,hi⟩) (by omega) (by omega)
  rw [hl'] at hc
  exact Nat.le_trans hc (h.part ⟨_,hi⟩ hd').2.2

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.five_rules
