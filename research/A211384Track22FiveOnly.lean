import A211384Track22FourListLeast

/-!
# A jump with only large prime factors is squarefree of length five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def AllOver (t y : Nat) := ∀ p, Factor y p → t≤p

structure FiveFactors (y p q r s u : Nat) : Prop where
  primes : IsPrime p ∧ IsPrime q ∧ IsPrime r ∧ IsPrime s ∧ IsPrime u
  order : p<q ∧ q<r ∧ r<s ∧ s<u
  product : y=p*(q*(r*(s*u)))

theorem five_sort {s : Nat} (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hs : IsPrime s) (hu : IsPrime u) (hi : p<q) (hj : q<r) (hk : r<s)
    (he : ¬(u=p ∨ u=q ∨ u=r ∨ u=s)) :
    ∃ i j k l m, FiveFactors (p*(q*(r*(s*u)))) i j k l m := by
  by_cases h₁ : u<p
  · exact ⟨u,p,q,r,s,⟨hu,hp,hq,hr,hs⟩,⟨h₁,hi,hj,hk⟩,by ac_rfl⟩
  by_cases h₂ : u<q
  · exact ⟨p,u,q,r,s,⟨hp,hu,hq,hr,hs⟩,⟨by omega,h₂,hj,hk⟩,by ac_rfl⟩
  by_cases h₃ : u<r
  · exact ⟨p,q,u,r,s,⟨hp,hq,hu,hr,hs⟩,⟨hi,by omega,h₃,hk⟩,by ac_rfl⟩
  by_cases h₄ : u<s
  · exact ⟨p,q,r,u,s,⟨hp,hq,hr,hu,hs⟩,⟨hi,hj,by omega,h₄⟩,by ac_rfl⟩
  exact ⟨p,q,r,s,u,⟨hp,hq,hr,hs,hu⟩,⟨hi,hj,hk,by omega⟩,rfl⟩

theorem AboveTwo.five_only (hg : AboveTwo) (b c : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → a y≤c*modulus y →
      y%15=1 ∧ ∃ p q r s u, FiveFactors y p q r s u := by
  obtain ⟨i,hi⟩ := hg.odd_four_distinct b c
  obtain ⟨j,hj⟩ := hg.four_list_least b c
  obtain ⟨k,hk⟩ := hg.five_product b
  refine ⟨i+j+k+2,?_⟩
  intro n y h hy hm
  have hv := h.low.1
  obtain ⟨d,hd,hd'⟩ := prime_factor hv
  have hi' := hy d ⟨hd,hd'⟩
  have := Nat.le_of_dvd (by omega : 0<y) hd'
  obtain ⟨p,q,r,s,hp,hq,hr,hs,_,ha,hb,hc,x,hx⟩ := hi n y h.before
    (by omega) h.low.2.1 h.odd h.low.2.2 hm
  have h₁ := hy p hp
  simp only [Nat.mul_assoc] at hx
  have he : ¬FourSupport p q r s x := by
    intro he
    rw [hx] at h hm
    have := hj n p q r s x h hp.prime hq.prime hr.prime hs.prime ha hb hc he hm
    omega
  have hh : ∃ u, IsPrime u ∧ u∣x ∧ ¬(u=p ∨ u=q ∨ u=r ∨ u=s) := by
    apply Classical.byContradiction
    exact fun ht => he (fun u hu hl => Classical.byContradiction fun hw => ht ⟨u,hu,hl,hw⟩)
  obtain ⟨u,hu,⟨v,hv'⟩,hne⟩ := hh
  have h₂ := hy u ⟨hu,⟨p*(q*(r*(s*v))),by rw [hx,hv'];ac_rfl⟩⟩
  rw [hv'] at hx
  have hv₀ : 0<v := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hx
    omega
  obtain ⟨l,hl,hl',_⟩ := short_factorization hv₀
  let m := p::q::r::s::u::l
  have ht : m.prod=y := by simp [m,hl',hx]
  have ht' : PrimesOver m k := by
    intro w hw
    have hp' : IsPrime w := by
      simp only [m,List.mem_cons] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|hw
      · exact hp.prime
      · exact hq.prime
      · exact hr.prime
      · exact hs.prime
      · exact hu
      exact hl w hw
    have hd : w∣y := by rw [←ht,list_perm_product (List.perm_cons_erase hw),List.prod_cons]
                        exact Nat.dvd_mul_right ..
    exact ⟨hp',by have := hy w ⟨hp',hd⟩;omega⟩
  obtain ⟨hm',he'⟩ := hk n y m h ht' (by rw [ht];exact Nat.dvd_refl _)
  have h₃ : l=[] := List.eq_nil_of_length_eq_zero (by simp only [m,List.length_cons] at hm';omega)
  have h₄ := (he' (by simp [m,h₃])).1
  rw [ht] at h₄
  have h₅ : v=1 := by simpa [h₃] using hl'.symm
  refine ⟨h₄,?_⟩
  rw [hx,h₅,Nat.mul_one]
  exact five_sort hp.prime hq.prime hr.prime hs.prime hu ha hb hc hne

end A211384Rounding
#print axioms A211384Rounding.five_sort
#print axioms A211384Rounding.AboveTwo.five_only
