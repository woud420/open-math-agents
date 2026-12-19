import A211384Track22FourOddDistinct
import A211384Track22FourOddLeast
import A211384Track22BoundedPart

/-!
# Prime subproducts of length at most four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

def PrimesOver (l : List Nat) (t : Nat) := ∀ p∈l, IsPrime p ∧ t≤p

theorem list_perm_product (h : l.Perm s) : l.prod=s.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.prod_cons,List.prod_cons,ih]
  | swap a b l => simp only [List.prod_cons,Nat.mul_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem list_product_divides (h : l.Sublist s) : l.prod∣s.prod := by
  obtain ⟨u,hu⟩ := h.exists_perm_append
  exact ⟨u.prod,by rw [list_perm_product hu,List.prod_append]⟩

theorem PrimesOver.mem (h : PrimesOver l t) (hp : IsPrime p) (hd : p∣l.prod) : p∈l := by
  induction l with
  | nil => have := Nat.le_of_dvd (by decide : 0<1) hd;have := hp.large;omega
  | cons q l ih =>
    obtain ⟨⟨hq,_⟩,hl⟩ := List.forall_mem_cons.mp h
    rw [List.prod_cons] at hd
    by_cases hh : p∣q
    · have := (hq.factors p hh).resolve_left (by have := hp.large;omega)
      exact List.mem_cons.mpr (.inl this)
    exact List.mem_cons_of_mem _ (ih hl ((hp.coprime_of_not_dvd hh).dvd_of_dvd_mul_left hd))

theorem PrimesOver.extract (h : PrimesOver l t) (hs : PrimesOver s u) (hd : s.prod∣l.prod) :
    ∃ v : List Nat, l.length=s.length+v.length ∧ l.prod=s.prod*v.prod := by
  induction s generalizing l with
  | nil => exact ⟨l,by simp,by simp⟩
  | cons p s ih =>
    obtain ⟨⟨hp,_⟩,ht⟩ := List.forall_mem_cons.mp hs
    rw [List.prod_cons] at hd
    have hh := List.perm_cons_erase (h.mem hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd))
    have he := list_perm_product hh
    rw [List.prod_cons] at he
    obtain ⟨k,hk⟩ := hd
    rw [he,Nat.mul_assoc] at hk
    have hr : PrimesOver (l.erase p) t := fun q hq =>
      h q (hh.mem_iff.mpr (List.mem_cons_of_mem _ hq))
    obtain ⟨v,hv,hu⟩ := ih hr ht ⟨k,Nat.eq_of_mul_eq_mul_left (by have := hp.large;omega) hk⟩
    exact ⟨v,by rw [hh.length_eq,List.length_cons,List.length_cons,hv];omega,
      by rw [he,hu,List.prod_cons,Nat.mul_assoc]⟩

theorem PrimesOver.four (h : PrimesOver l t) (hl : l.length≤4)
    (hp : Factor l.prod p) (hq : Factor l.prod q) (hr : Factor l.prod r)
    (hu : Factor l.prod u) (hd : p*(q*(r*u))∣l.prod) :
    t≤p ∧ l.prod=p*(q*(r*u)) := by
  have hs : PrimesOver [p,q,r,u] 0 := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    exact ⟨by rcases hw with rfl|rfl|rfl|rfl <;>
      first | exact hp.prime | exact hq.prime | exact hr.prime | exact hu.prime, Nat.zero_le _⟩
  obtain ⟨v,hv,he⟩ := h.extract hs (by simpa using hd)
  have hi : v=[] := List.eq_nil_of_length_eq_zero (by simp at hv;omega)
  exact ⟨(h p (h.mem hp.prime hp.dvd)).2,by simpa [hi] using he⟩

end A211384Rounding
#print axioms A211384Rounding.list_perm_product
#print axioms A211384Rounding.list_product_divides
#print axioms A211384Rounding.PrimesOver.mem
#print axioms A211384Rounding.PrimesOver.extract
#print axioms A211384Rounding.PrimesOver.four
