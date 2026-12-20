import A211384Track22FiniteEqualPairs

/-!
# Number and order of the prime deletions at the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem delete_card (hp : IsPrime p) (hx : 0<x) (ho : l.Pairwise (· > ·)) (hl : ∀ d∈l, Removed p x d) :
    l.length+1≤(p*x).primeFactors.card := by
  have hn := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hx
  let f := fun i=>x/i
  have hm : ∀ d∈l.toFinset, f d∈(p*x).primeFactors.erase p ∧ x=f d*d := by
    intro d hd
    obtain ⟨r,hr,hne,he⟩ := hl _ (List.mem_toFinset.mp hd)
    have hh : f d=r := by unfold f;rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<r*d))]
    rw [hh]
    exact ⟨Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,
      Nat.dvd_mul_left_of_dvd (show r∣x from ⟨d,he⟩) _,hn.ne'⟩⟩,he⟩
  have hi : Set.InjOn f l.toFinset := by
    intro i h₁ j h₂ he
    have hv := (hm i h₁).2
    exact Nat.mul_left_cancel (Nat.pos_of_mul_pos_right (by omega : 0<f i*i))
      (by rw [←hv,he,←(hm j h₂).2])
  have ht := Finset.card_le_card (show l.toFinset.image f ⊆ (p*x).primeFactors.erase p by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (hm j hj).1)
  rw [Finset.card_image_of_injOn hi,List.toFinset_card_of_nodup
    (ho.imp (fun h=>Ne.symm (Nat.ne_of_lt h)))] at ht
  have he : p∈(p*x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp,Nat.dvd_mul_right ..,hn.ne'⟩
  rw [Finset.card_erase_of_mem he] at ht
  have := Finset.card_pos.mpr (show (p*x).primeFactors.Nonempty from ⟨p,he⟩)
  omega

theorem delete_order (h : TieLeast p (p*x)) (hl : j< i)
    (he : x=r*i) (hv : x=s*j) (hr : IsPrime r) (hn : r≠p) : p<r ∧ r<s := by
  have hp := h.2 r ⟨hr,Nat.dvd_mul_left_of_dvd (show r∣x from ⟨i,he⟩) _⟩
  have hu := Nat.mul_lt_mul_of_pos_left hl (Nat.zero_lt_of_lt hr.large)
  exact ⟨by omega,Nat.lt_of_mul_lt_mul_right (by omega : r*j<s*j)⟩

theorem delete_triple (h : TieLeast p (p*x)) (hx : 0<x)
    (hi : Removed p x i) (hj : Removed p x j) (hk : Removed p x k)
    (hl : j< i) (hu : k<j) :
    ∃ r s t w, IsPrime r ∧ IsPrime s ∧ IsPrime t ∧ p<r ∧ r<s ∧ s<t ∧ 0<w ∧
      x=r*(s*(t*w)) ∧ i=s*(t*w) ∧ j=r*(t*w) ∧ k=r*(s*w) := by
  obtain ⟨r,hr,hr',h₁⟩ := hi
  obtain ⟨s,hs,hs',h₂⟩ := hj
  obtain ⟨t,ht,_,h₃⟩ := hk
  obtain ⟨hp,h₄⟩ := delete_order h hl h₁ h₂ hr hr'
  have h₅ := (delete_order h hu h₂ h₃ hs hs').2
  have fr : Factor x r := ⟨hr,i,h₁⟩
  have fs : Factor x s := ⟨hs,j,h₂⟩
  have ft : Factor x t := ⟨ht,k,h₃⟩
  obtain ⟨w,he⟩ := ((fr.coprime fs (by omega)).mul_right (fr.coprime ft (by omega))).mul_dvd_of_dvd_of_dvd
    fr.dvd ((fs.coprime ft (by omega)).mul_dvd_of_dvd_of_dvd fs.dvd ft.dvd)
  rw [Nat.mul_assoc,Nat.mul_assoc] at he
  refine ⟨r,s,t,w,hr,hs,ht,hp,h₄,h₅,?_,he,?_,?_,?_⟩
  · rw [he] at hx
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hx))
  · exact Nat.mul_left_cancel (by omega : 0<r) (h₁.symm.trans he)
  · exact Nat.mul_left_cancel (by omega : 0<s) (by rw [←h₂,he,Nat.mul_left_comm])
  exact Nat.mul_left_cancel (by omega : 0<t) (by rw [←h₃,he];ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.delete_card
#print axioms A211384Rounding.delete_order
#print axioms A211384Rounding.delete_triple
