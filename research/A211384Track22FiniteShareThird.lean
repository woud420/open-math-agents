import A211384Track22FiniteSharePeak

/-!
# Three necessary deletions force three distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieFree.third_share (h : TieFree p x b (K p (q*x)*j) l)
    (hp : IsPrime p) (hq : 1<q) (hx : 0<x)
    (hd : d∈l) (hi : i∈l) (hu : u∈l) (h₁ : d≠i) (h₂ : d≠u) (h₃ : i≠u) :
    ThreeDistinct (residual (tieShare p q x) j) := by
  have hp' : 0<p := by have := hp.large;omega
  have hs : ∀ y∈l, ∃ z r, TieAssigned p x b l y z r ∧ r∣residual (tieShare p q x) j := by
    intro y hy
    obtain ⟨z,r,hr,he,_⟩ := h.assign hp hx hy
    have ha := tie_at_pos (x:=x) hp' hr.pos
    have hb : 0<tieDiscount p x b z := Nat.pos_of_dvd_of_pos (residual_dvd ..) ha
    refine ⟨z,r,hr,Nat.dvd_trans he (Nat.dvd_trans ?_ (share_at hp.large hq hx
      (Nat.dvd_trans hr.dvd (h.deleted y hy).dvd)))⟩
    exact (residual_spec hb).mpr (Nat.dvd_trans (residual_dvd ..)
      ((residual_spec ha).mp (Nat.dvd_refl _)))
  obtain ⟨_,r,hr,hr'⟩ := hs d hd
  obtain ⟨_,s,hs',hs''⟩ := hs i hi
  obtain ⟨_,t,ht,ht'⟩ := hs u hu
  have hv := fun v hv=>Nat.pos_of_dvd_of_pos (h.deleted v hv).dvd hx
  exact ⟨r,s,t,hr.prime,hs'.prime,ht.prime,
    hs'.distinct hr hp' hi hd (hv i hi) (hv d hd) h₁,
    ht.distinct hr hp' hu hd (hv u hu) (hv d hd) h₂,
    ht.distinct hs' hp' hu hi (hv u hu) (hv i hi) h₃,hr',hs'',ht'⟩

end A211384Rounding
#print axioms A211384Rounding.TieFree.third_share
