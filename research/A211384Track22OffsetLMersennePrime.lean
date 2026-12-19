import A211384Track22OffsetLMersenneGap

/-!
# Large low Mersenne numbers have prime exponent congruent to one modulo four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mersenne_five (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n r, OddBand n b (2^r-1) → IsPrime r → w≤r →
      r%4=1 ∧ a (2^r-1)≤b*modulus (2^r-1) ∧
      ∃ l : List Nat, PrimesOver l t ∧ l.prod=2^r-1 ∧ l.length=5 := by
  obtain ⟨u,hu⟩ := hg.mersenne_gap b
  obtain ⟨v,hv⟩ := hg.four_back b
  obtain ⟨w,hw⟩ := hg.five_product b
  refine ⟨u+v+w+t+5,?_⟩
  intro n r h hr hl
  obtain ⟨hx,hn,hc⟩ := h.low
  obtain ⟨l,hp,he,_⟩ := short_factorization (by omega : 0<2^r-1)
  have hs : PrimesOver l r := by
    intro p hh
    have hd : p∣2^r-1 := by
      rw [←he,list_perm_product (List.perm_cons_erase hh),List.prod_cons]
      exact Nat.dvd_mul_right ..
    exact ⟨hp p hh,mersenne_large hr (hp p hh).large hd⟩
  have hd : l.prod∣2^r-1 := by rw [he];exact Nat.dvd_refl _
  obtain ⟨ht,ht'⟩ := hw n _ l h
    (fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩) hd
  have h₀ : l.length=5 := by
    by_cases hh : l.length≤4
    · have h₁ := hv n _ l h
        (fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩) hd (by omega) hh
      rw [he,show 2^r-1-1=2^r-2 by omega] at h₁
      have := hu n r h.before (by omega) (odd_prime_not_even hr (by omega)) hn
      omega
    omega
  obtain ⟨hm,ha,_⟩ := ht' h₀
  rw [he] at hm ha
  exact ⟨mersenne_mod15 hr.large hm,ha,l,
    (fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩),he,h₀⟩

theorem mersenne_quotient (hd : r∣k) (hl : r<k) (hx : 1<r)
    (he : 2^k-1=(2^r-1)*x) : r≤x := by
  have hi : 2*r≤k := by
    obtain ⟨u,hu⟩ := hd
    have hs : 1<u := Nat.lt_of_mul_lt_mul_left (a:=r) (by rw [Nat.mul_one,←hu];exact hl)
    rw [hu,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hs
  have hh := Nat.pow_le_pow_of_le (by decide : 1<2) hi
  rw [Nat.mul_comm 2 r,Nat.pow_mul,Nat.pow_two] at hh
  have := Nat.lt_two_pow_self (n:=k)
  have ha := Nat.lt_two_pow_self (n:=r)
  apply Nat.le_of_not_lt
  intro hv
  have hb := Nat.mul_le_mul_left (2^r) (by omega : x≤2^r-1)
  rw [Nat.mul_sub_one] at hb
  have := Nat.mul_le_mul_right x (by omega : 2^r-1≤2^r)
  omega

theorem AboveTwo.mersenne_prime (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n k, OddBand n b (2^k-1) → w≤k → IsPrime k ∧ k%4=1 := by
  obtain ⟨t,ht⟩ := hg.five_large b
  obtain ⟨v,hv⟩ := hg.triples.large_factor b t
  obtain ⟨u,hu⟩ := hg.mersenne_five b t
  obtain ⟨w,hw⟩ := hg.mersenne_factor b (u+v+10)
  refine ⟨w,?_⟩
  intro n k h hk
  obtain ⟨r,hr,hl,hd⟩ := hw n k h hk
  have he := mersenne_dvd hd hr.large
  have hi := Nat.lt_two_pow_self (n:=r)
  have hc : OddBand n b (2^r-1) := ⟨h.before,h.part he (by omega),
    fun hd' => h.odd (Nat.dvd_trans hd' he)⟩
  obtain ⟨hm,_,l,hs,hx,h₁⟩ := hu n r hc hr (by omega)
  by_cases hz : r=k
  · subst k;exact ⟨hr,hm⟩
  obtain ⟨x,h₂⟩ := he
  have hkp : 0<k := Nat.pos_of_ne_zero (fun he => by rw [he] at h₂;simp at h₂;have := h.low.1;rw [he] at this;contradiction)
  have hh := mersenne_quotient hd (by have := Nat.le_of_dvd (by omega : 0<k) hd;omega)
    hr.large h₂
  have h₃ : x∣2^k-1 := by rw [h₂];exact Nat.dvd_mul_left ..
  obtain ⟨_,hn,hb⟩ := h.part h₃ (by omega)
  obtain ⟨p,hp,hp',ht'⟩ := hv n x h.before (by omega) hn
    (fun hd' => h.odd (Nat.dvd_trans hd' h₃)) hb
  have h₄ := (ht n _ (p::l) h (List.forall_mem_cons.mpr ⟨⟨hp,ht'⟩,hs⟩)
    (by rw [List.prod_cons,hx,h₂,Nat.mul_comm p];exact Nat.mul_dvd_mul_left _ hp')).1
  rw [List.length_cons] at h₄
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mersenne_five
#print axioms A211384Rounding.mersenne_quotient
#print axioms A211384Rounding.AboveTwo.mersenne_prime
