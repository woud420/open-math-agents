import A211384Track22ThirdLarge

/-!
# Three distinct primes with prescribed lower bounds on the cofactors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def LargeDeletion (y t p : Nat) := IsPrime p ∧ ∃ u, y=p*u ∧ t≤u
def ThreeLarge (y t : Nat) := ∃ p q r, LargeDeletion y t p ∧ LargeDeletion y t q ∧
  LargeDeletion y t r ∧ p≠q ∧ p≠r ∧ q≠r

theorem LargeDeletion.dvd (h : LargeDeletion y t p) : p∣y :=
  let ⟨u,hu,_⟩ := h.2
  ⟨u,hu⟩

theorem make_three (hd : ThreeDistinct y)
    (hh : ∀ p q, IsPrime p → IsPrime q → p<q → p∣y → q∣y →
      ∃ r u, IsPrime r ∧ y=r*u ∧ r≠p ∧ r≠q ∧ t≤u) : ThreeLarge y t := by
  have hf (p q) (hp : IsPrime p) (hq : IsPrime q) (hl : p≠q) (ha : p∣y) (hb : q∣y) :
      ∃ r, LargeDeletion y t r ∧ r≠p ∧ r≠q := by
    by_cases he : p<q
    · obtain ⟨r,u,hr,hu,h₁,h₂,h₃⟩ := hh p q hp hq he ha hb
      exact ⟨r,⟨hr,u,hu,h₃⟩,h₁,h₂⟩
    obtain ⟨r,u,hr,hu,h₁,h₂,h₃⟩ := hh q p hq hp (by omega) hb ha
    exact ⟨r,⟨hr,u,hu,h₃⟩,h₂,h₁⟩
  obtain ⟨i,j,_,hi,hj,_,hij,_,_,hd,he,_⟩ := hd
  obtain ⟨p,hp,h₁,_⟩ := hf i j hi hj hij hd he
  obtain ⟨q,hq,h₂,_⟩ := hf p i hp.1 hi h₁ hp.dvd hd
  obtain ⟨r,hr,h₃,h₄⟩ := hf q p hq.1 hp.1 h₂ hq.dvd hp.dvd
  exact ⟨p,q,r,hp,hq,hr,by omega,by omega,by omega⟩

theorem AboveTwo.three_large (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → Q 2 y≤b → a y≤b*modulus y →
      ThreeLarge y t := by
  obtain ⟨u,hu⟩ := hg.third_large b t
  obtain ⟨v,hv⟩ := hg.distinct b
  exact ⟨u+v,fun n y h hy hl hc hm =>
    make_three (hv n y h (by omega) hl hc hm) (fun p q => hu n y p q h (by omega) hl hc hm)⟩

theorem ThreeLarge.odd_pair (h : ThreeLarge y t) :
    ∃ p q, LargeDeletion y t p ∧ LargeDeletion y t q ∧ p≠2 ∧ q≠2 ∧ p≠q := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃⟩ := h
  by_cases he : p=2
  · exact ⟨q,r,hq,hr,by omega,by omega,h₃⟩
  by_cases hf : q=2
  · exact ⟨p,r,hp,hr,he,by omega,h₂⟩
  exact ⟨p,q,hp,hq,he,hf,h₁⟩

end A211384Rounding
#print axioms A211384Rounding.make_three
#print axioms A211384Rounding.AboveTwo.three_large
#print axioms A211384Rounding.ThreeLarge.odd_pair
