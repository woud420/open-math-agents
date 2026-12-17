import A211384Reflect19Strip

/-!
# A bound from any earlier term on a short interval

If two indices divisible by d occur in the k steps immediately before
i, the width of those steps exceeds a(d).  For a tight product p q the
width is an explicit remainder power, giving simultaneous restrictions
on all prime divisors of n and their predecessors.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r s e f g i j k d t : ℕ}

theorem two_multiples (hd : 0<d) (hk : k ≤ i)
    (hs : a i - a (i-k) ≤ a d) : k < 2*d := by
  by_contra! h
  let j := i-1-(i-1)%d
  have hm : (i-1)%d<d := Nat.mod_lt _ hd
  have hl : i-k≤j-d := by unfold j;omega
  have hh : j < i ∧ d≤j := by unfold j;omega
  have ht : d∣j := by
    refine ⟨(i-1)/d,?_⟩
    have := Nat.mod_add_div (i-1) d
    unfold j;omega
  have hu := Nat.dvd_sub (term_dvd ht) (term_dvd (Nat.dvd_sub ht (dvd_refl d)))
  have hv := increasing (show j-d<j by omega)
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) hu
  have h₁ := increasing.monotone hl
  have h₂ := increasing hh.1
  omega

theorem strip_size (h : Tight n) (hp : p.Prime) (hq : q.Prime)
    (hd : p*q ∣ n) (ho : q<p) (hr : 1<r) (ha : a p=r^e) (hb : a q=r^f) :
    p%(q-1) ≤ r^(e%f) ∧
    ∀ s, s.Prime → s∣n → r^(e%f)<a s → p%(q-1)<2*(s-1) := by
  have hk := Nat.mod_lt p (show 0<q-1 by have := hq.one_lt;omega)
  have hpq := Nat.le_mul_of_pos_left q hp.pos
  have hv := (strip h hp hq hd ho hr ha hb).2
  have hl : p%(q-1) ≤ p*q := by omega
  constructor
  · have h₀ := increasing.add_le_nat (p%(q-1)) (p*q-p%(q-1))
    rw [Nat.add_sub_of_le hl] at h₀
    omega
  intro s hs hs' hs''
  obtain ⟨h₁,_,h₂⟩ := h.prime hs hs'
  exact two_multiples (by omega) hl (by omega)

theorem strip_marker (h : Tight n) (hp : p.Prime) (hq : q.Prime)
    (hd : p*q ∣ n) (ho : q<p) (hr : 1<r) (ha : a p=r^e) (hb : a q=r^f)
    (hs : s.Prime) (hs' : s∣n) (hc : a s=r^g) (ht : s-1≤p%(q-1)) :
    (e+f)%g ≤ e%f ∧ ((e+f)%g=e%f → s-1∣p*q-p%(q-1)) := by
  obtain ⟨h₁,_,h₂⟩ := h.prime hs hs'
  have hg : 0<g := by
    have : s≤a s := increasing.id_le s
    by_contra! hh
    rw [show g=0 by omega,pow_zero] at hc
    omega
  let j := p*q-1-(p*q-1)%(s-1)
  have hm := Nat.mod_lt (p*q-1) (show 0<s-1 by omega)
  have hk := Nat.mod_lt p (show 0<q-1 by have := hq.one_lt;omega)
  have hpq := Nat.le_mul_of_pos_left q hp.pos
  have hl : p*q-p%(q-1)≤j := by unfold j;omega
  have hh : j < p*q := by unfold j;omega
  have hj : s-1∣j := by
    refine ⟨(p*q-1)/(s-1),?_⟩
    have := Nat.mod_add_div (p*q-1) (s-1)
    unfold j;omega
  have hu : a (p*q)=r^(e+f) := by rw [h.mul hd,ha,hb,pow_add]
  have hd' := term_dvd hj
  rw [show a (s-1)=r^g-1 by omega] at hd'
  obtain ⟨h₀,h₃⟩ := marker_bound hr hg hu hh hd' (strip h hp hq hd ho hr ha hb).2 hl
  exact ⟨h₀,fun h₄ => by rwa [h₃ h₄]⟩

end A211384Reflect19
#print axioms A211384Reflect19.two_multiples
#print axioms A211384Reflect19.strip_size
#print axioms A211384Reflect19.strip_marker
