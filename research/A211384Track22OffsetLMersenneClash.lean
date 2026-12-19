import A211384Track22OffsetLMersenneBlock

/-!
# The two projected low indices six and ten times the exponent contradict spacing
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem mersenne_project (h : Prior n) (hy : y%4=3)
    (hd : d∣y-1) (ho : ¬2∣d) (hn : 2*y<n)
    (hc : Q 2 (y-1)≤b) : Q 2 (2*d)≤b := by
  have hi := (twoPrime.coprime_of_not_dvd ho).mul_dvd_of_dvd_of_dvd
    (by omega : 2∣y-1) hd
  obtain ⟨k,hk⟩ := hi
  have ht : ¬2∣k := by
    rintro ⟨u,hu⟩
    rw [hu,Nat.mul_assoc,Nat.mul_left_comm d 2] at hk
    omega
  have hv : 0<d := by omega
  rw [Nat.mul_comm] at hk
  rw [hk] at hc
  exact Nat.le_trans (h.scale twoPrime (by omega) (by omega)
    (.inr ht) (by omega)) hc

theorem mersenne_pair (hr : IsPrime r) (hp : IsPrime p) (hi : p<r)
    (h : OddBand n b l.prod) (hs : PrimesOver l t) (he : l.prod=2^r-1)
    (hl : l.length=5) (hu : p≤5) (ho' : 3≤p) (hh : l.prod%p=1)
    (hb : ∀ s : List Nat, PrimesOver s t → s.prod∣l.prod →
      1<s.prod → s.length≤4 → Q 2 (s.prod-1)≤Q 2 s.prod) :
    Q 2 (2*(p*r))≤b := by
  have h₀ := hp.large
  have hd := Nat.pow_dvd_pow 2 (by omega : 2≤r)
  rw [show 2^2=4 by decide] at hd
  have ho : l.prod%4=3 := by have := h.low.1;omega
  obtain ⟨s,h₁,h₂,h₃,h₄,h₅⟩ := mersenne_block hp (by omega) hh ho
  have h₆ : PrimesOver s t := fun q hq => hs q (h₁ hq)
  have h₇ := mersenne_order_list hr h₆ (by rw [←he];exact h₃)
  have h₈ : p∣s.prod-1 := by
    have := Nat.dvd_sub_mod (n:=p) s.prod
    rwa [h₄] at this
  have h₉ : ¬p∣r := fun hf => by rcases hr.factors p hf with hf|hf <;> omega
  have h₁₀ := (hp.coprime_of_not_dvd h₉).mul_dvd_of_dvd_of_dvd h₈ h₇
  have hl' := hb s h₆ h₃ (by omega) (by omega)
  obtain ⟨_,hn,hc⟩ := h.part h₃ (by omega)
  have hp' := odd_prime_not_even hp ho'
  exact mersenne_project h.before h₅ h₁₀
    (by
      intro hx
      exact odd_prime_not_even hr (by omega) ((twoPrime.coprime_of_not_dvd hp').dvd_of_dvd_mul_left hx))
    hn (Nat.le_trans hl' hc)

theorem AboveTwo.mersenne_clash (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n r, OddBand n b (2^r-1) → IsPrime r → r<w := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.four_back b
  obtain ⟨w,hw⟩ := hg.mersenne_five b v
  refine ⟨u+v+w+10,?_⟩
  intro n r h hr
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨ht,_,l,hl,he,h₁⟩ := hw n _ h hr (by omega)
  have hs : OddBand n b l.prod := he.symm ▸ h
  have hb := fun s => hv n _ s hs
  have h₂ : 2^r%15=2 := by
    rw [←mersenne_mod (by decide : 1<15) (by decide : 2^4%15=1),ht]
  have h₀ := Nat.lt_two_pow_self (n:=r)
  have h₅ : l.prod%15=1 := by
    have hi : 2^r=2+15*(2^r /15) := by
      have ht' := Nat.mod_add_div (2^r) 15
      rw [h₂] at ht'
      exact ht'.symm
    have hi' : l.prod=1+15*(2^r /15) := by omega
    rw [hi',Nat.add_mul_mod_self_left]
  have hx (p) (hp : p∣15) (hu : 1<p) : l.prod%p=1 := by
    rw [←Nat.mod_mod_of_dvd l.prod hp,h₅,Nat.mod_eq_of_lt hu]
  have ha := mersenne_pair hr threePrime (by omega) hs hl he h₁ (by decide) (by decide) (hx _ (by decide) (by decide)) hb
  have hc := mersenne_pair hr fivePrime (by omega) hs hl he h₁ (by decide) (by decide) (hx _ (by decide) (by decide)) hb
  have h₃ := Nat.lt_two_pow_self (n:=r-4)
  rw [←show r-4+4=r by omega,Nat.pow_add] at he
  have := hs.low.2.1
  exact hu n _ _ h.before (by omega) (by omega) (by omega) (by omega) ha hc

end A211384Rounding
#print axioms A211384Rounding.mersenne_project
#print axioms A211384Rounding.mersenne_pair
#print axioms A211384Rounding.AboveTwo.mersenne_clash
