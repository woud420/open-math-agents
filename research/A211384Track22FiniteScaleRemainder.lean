import A211384Track22FiniteScaleRoots
import A211384Track22FiniteTieSliceLeast
import A211384Track22FiniteSpanWindowFiveDouble
import A211384Track22FiniteSpanWindowPreEven
import A211384Track22OriginEqual

/-!
# Lower endpoints at the square root of the full base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem TieLeast.remainder (h : TieLeast p (p*x)) (hs : SmallFour (p*x))
    (hx : 0<x) (hr : IsPrime r) (hu : IsPrime u) (he : x=r*(u*t)) : p≤t := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd⟩ := hs
  have hv : ∃ s, Factor (p*x) s ∧ s≠p ∧ s≠r ∧ s≠u := by
    by_cases h₁ : a≠p ∧ a≠r ∧ a≠u
    · exact ⟨a,ha,h₁⟩
    by_cases h₂ : b≠p ∧ b≠r ∧ b≠u
    · exact ⟨b,hb,h₂⟩
    by_cases h₃ : c≠p ∧ c≠r ∧ c≠u
    · exact ⟨c,hc,h₃⟩
    exact ⟨d,hd,by omega,by omega,by omega⟩
  obtain ⟨s,hs,hp,ht,hv⟩ := hv
  have hi := h.2 _ hs
  have hj := hs.prime.large
  have hk := (hs.prime.coprime_of_not_dvd (fun hv=>hp
    ((h.1.factors _ hv).resolve_left (by omega)))).dvd_of_dvd_mul_left hs.dvd
  rw [he] at hk hx
  have hs' := (hs.prime.coprime_of_not_dvd (fun hv=>ht
    ((hr.factors _ hv).resolve_left (by omega)))).dvd_of_dvd_mul_left hk
  have hs'' := (hs.prime.coprime_of_not_dvd (fun hh=>hv
    ((hu.factors _ hh).resolve_left (by omega)))).dvd_of_dvd_mul_left hs'
  exact Nat.le_trans hi (Nat.le_of_dvd
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hx)) hs'')

theorem TieLeast.root (h : TieLeast p (p*x)) (hs : SmallFour (p*x)) (hx : 0<x)
    (hi : Removed p x i) (hj : Removed p x j) (hh : i<j) :
    Nat.sqrt (p*x)≤j := by
  obtain ⟨r,s,t,hr,hs',_,_,_,ht,hv,he⟩ := hi.common hj hx hh
  have hu := h.remainder hs hx hs' hr (by rw [←ht,Nat.mul_comm s,←he])
  have hd : p*x≤ i*j := by
    rw [he,Nat.mul_left_comm,hv]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm p];exact Nat.mul_le_mul_left _ hu)
  exact Nat.le_of_not_lt fun hh'=>Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hd)
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hh hh') hh')

end A211384Rounding
#print axioms A211384Rounding.TieLeast.remainder
#print axioms A211384Rounding.TieLeast.root
