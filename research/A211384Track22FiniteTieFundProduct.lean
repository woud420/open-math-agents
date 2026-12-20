import A211384Track22FiniteTieFundExact

/-!
# The exact common divisor is the LCM of the costs of an optimal cover
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieBasis.cost_lcm (h : TieBasis p x (Q p x/tieShare p q x) l)
    (hp : 0<p) (hx : 0<x) :
    tieShare p q x∣b ↔ ∀ d∈l, tieCost p q x d∣b := by
  have hg := (tie_share_dvd p q x).1
  have hu := Nat.pos_of_dvd_of_pos hg (q_pos hp hx)
  constructor
  · exact fun hb d _=>Nat.dvd_trans (residual_dvd ..) hb
  intro he
  by_contra! hn
  obtain ⟨t,ht,hd,hh⟩ := missing_prime hu hn
  rw [←tie_fund_divisor hg (q_pos hp hx)] at hd
  obtain ⟨i,u,d,hs,hi,hv⟩ := h.cover _ ht hd
  have ht' := hs.tie_top hp ht hi (h.deleted _ hv).dvd
  have hv' := (residual_spec hu).mp (he _ hv)
  rw [Nat.mul_comm b] at hv'
  exact hh _ (ht.coprime_of_not_dvd ht') hv'

theorem tie_charges_dvd (f : Nat → Nat) (hd : d∈l) : f d∣(l.map f).prod := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hd with rfl|he
    · exact Nat.dvd_mul_right ..
    exact Nat.dvd_trans (ih he) (Nat.dvd_mul_left ..)

theorem TieBasis.net (h : TieBasis p x (Q p x/tieShare p q x) l)
    (hp : IsPrime p) (hq : IsPrime q) (hx : 0<x) :
    tieShare p q x ∣ (l.map (tieNet p q x)).prod := by
  have hp' := hp.large
  apply (h.cost_lcm (by omega) hx).mpr
  intro d hd
  apply Nat.dvd_trans _ (tie_charges_dvd _ hd)
  obtain ⟨r,hr,_,rfl⟩ := h.deleted _ hd
  exact tie_cost_net hp.large hq.large hr.large (Nat.pos_of_mul_pos_left hx)

theorem TieBasis.cost_product (h : TieBasis p x (Q p x/tieShare p q x) l)
    (hp : 0<p) (hx : 0<x) :
    tieShare p q x ∣ (l.map (tieCost p q x)).prod :=
  (h.cost_lcm hp hx).mpr fun _ hd=>tie_charges_dvd _ hd

end A211384Rounding
#print axioms A211384Rounding.TieBasis.cost_lcm
#print axioms A211384Rounding.tie_charges_dvd
#print axioms A211384Rounding.TieBasis.net
#print axioms A211384Rounding.TieBasis.cost_product
