import A211384Track22FiniteTieFreePriced

/-!
# Removing any two prime powers leaves a large cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_residue_escape (ht : IsPrime t) (hu : 0<u)
    (hd : t∣residual u v) (hv : 0<v) :
    ∃ k, t^k∣u ∧ ¬t^k∣v := by
  obtain ⟨k,y,he,hn⟩ := strip_power hv ht
  have hh : t^k∣v := ⟨y,he⟩
  refine ⟨k+1,tie_extra_power ht hu hd hh,?_⟩
  rw [he,Nat.pow_succ]
  exact fun hc=>hn (Nat.dvd_of_mul_dvd_mul_left
    (Nat.pow_pos (by have := ht.large;omega : 0<t)) hc)

theorem tie_excluded_two (hu : 0<u) (hv : 0<v)
    (hh : ThreeDistinct (residual u v)) (r s : Nat) :
    ∃ t k, IsPrime t ∧ t≠r ∧ t≠s ∧ t^k∣u ∧ ¬t^k∣v := by
  obtain ⟨p,q,j,hp,hq,hj,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh
  have he : ∃ t, IsPrime t ∧ t≠r ∧ t≠s ∧ t∣residual u v := by
    by_cases ht : p=r ∨ p=s
    · by_cases ht' : q=r ∨ q=s
      · exact ⟨j,hj,by omega,by omega,h₆⟩
      exact ⟨q,hq,by omega,by omega,h₅⟩
    exact ⟨p,hp,by omega,by omega,h₄⟩
  obtain ⟨t,ht,hr,hs,hd⟩ := he
  obtain ⟨k,he⟩ := tie_residue_escape ht hu hd hv
  exact ⟨t,k,ht,hr,hs,he⟩

theorem tie_reduce_prime (ht : IsPrime t) (hr : IsPrime r) (hs : IsPrime s)
    (hh : t≠r) (hg : t≠s)
    (hd : t^k∣u) (he : u=r^i*(s^j*v)) : t^k∣v := by
  have h₁ := ht.large
  have h₂ := ht.coprime_of_not_dvd (fun hv=>hh ((hr.factors t hv).resolve_left (by omega)))
  have h₃ := ht.coprime_of_not_dvd (fun hv=>hg ((hs.factors t hv).resolve_left (by omega)))
  rw [he] at hd
  exact ((h₃.pow_right j).pow_left k).dvd_of_dvd_mul_left
    (((h₂.pow_right i).pow_left k).dvd_of_dvd_mul_left hd)

end A211384Rounding
#print axioms A211384Rounding.tie_residue_escape
#print axioms A211384Rounding.tie_excluded_two
#print axioms A211384Rounding.tie_reduce_prime
