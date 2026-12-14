import A211384GreedyNormalize

/-!
# Descent with a missing factor at a composite half index
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def scale (p : ℕ) := (a (p^2-1) / a (p-1) - 1) / a p

theorem scale_eq {p : ℕ} (hp : p.Prime) (h₃ : 3≤p) (hu : Bad (p^2)) :
    0<scale p ∧ a (p^2-1)=a (p-1)*(a p*scale p+1) := by
  obtain ⟨H,hH,hv⟩ := normalize hp h₃ hu
  have he : scale p=H := by
    unfold scale
    rw [hv,Nat.mul_div_cancel_left _ (pos _ (by omega)),Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (pos _ hp.pos)]
  rw [he]
  exact ⟨hH,hv⟩

theorem half_bound {p q : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) :
    let r := missing (a q) (a (p-1))
    let H := scale p
    let G := a q-a (q-1)
    budget q H r≤a (q-1) →
      H*a q*a (q-1)∣(a q).gcd (a (q-1))*r*a (p-1) ∧
      (H≤2*r ∨ (H*G≤r*G+(r+1)^2 ∧ G≤2*r ∧ (r<G → H≤2*r+1))) := by
  intro r H G hs
  obtain ⟨hh,hv⟩ := scale_eq hp (by omega) hu
  obtain ⟨hr,hE,_,hcp⟩ := missing_factor hq he hv
  have h₀ := increasing (show q-1<q by omega)
  have hr' : r<a q := ((budget_ge hq hr).trans hs).trans_lt h₀
  obtain ⟨d,t,hd,_,ht,hy,_,h,h',_⟩ := transfer hp hq he hv hh hr hr' hE hs
  have hc : (a q).gcd (a (q-1))∣G :=
    Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  refine ⟨?_,uniform hd ht hr (Nat.sub_pos_of_lt h₀) hc hcp h h'⟩
  obtain ⟨k,hk⟩ := hcp.dvd_of_dvd_mul_right h'
  refine ⟨k,?_⟩
  rw [mul_assoc,hy,mul_left_comm,←mul_assoc _ (_ / _) t,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),hk]
  ring

theorem criterion {p q : ℕ} (hp : p.Prime) (hq : 26≤q)
    (hn : ¬q.Prime) (he : p+1=2*q) (hu : Bad (p^2)) :
    let r := missing (a q) (a (p-1))
    budget q (scale p) r≤a (q-1) →
    2*r+(r+1)^2 < 2*scale p → Earlier (p^2) := by
  intro r hs hb
  have h₀ := missing_pos (a (p-1)) (pos q (by omega))
  change 0<r at h₀
  have h₁ : 2*r<scale p := by nlinarith only [hb,sq_nonneg r]
  obtain ⟨h₂,_,_⟩ := ((half_bound hp (by omega) he hu hs).2).resolve_left h₁.not_ge
  have h₃ := increasing (show q-1<q by omega)
  have h₄ : a q=a (q-1)+1 := by
    by_contra! h
    have h₅ : 2≤a q-a (q-1) := by omega
    change scale p*(a q-a (q-1))≤r*(a q-a (q-1))+(r+1)^2 at h₂
    nlinarith only [h₂,hb,Nat.mul_le_mul_left (scale p-r) h₅,
      Nat.sub_add_cancel (show r≤scale p by omega),
      congrArg (· * (a q-a (q-1))) (Nat.sub_add_cancel (show r≤scale p by omega))]
  exact ⟨q,lt_of_lt_of_le (show q<p by omega) (Nat.le_self_pow (by decide) _),
    by omega,hn,by omega,by omega,h₄⟩

#print axioms criterion
end A211384Greedy
