import A211384Reflect19Power

/-!
# The last multiples of q−1 before a tight product p q

Suppose p and q are odd primes with q < p, p q divides a tight n and
a(p) = r^e, a(q) = r^f.  Let k = p mod (q−1).  Then the increase in
the last k positions is exactly r^(e mod f).  This gives a congruence
test for any other prime whose term is a power of the same base.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r s e f g i j k d t : ℕ}

private theorem pow_residue (hr : 1<r) (hf : 0<f) :
    0<r^(e%f) ∧ r^(e%f)≤r^f-1 ∧ r^e ≡ r^(e%f) [MOD r^f-1] := by
  have h₀ := (Nat.pow_lt_pow_iff_right hr).mpr (Nat.mod_lt e hf)
  have h₁ : r^f ≡ 1 [MOD r^f-1] :=
    Nat.modEq_sub (pow_pos (show 0<r by omega) _)
  refine ⟨pow_pos (by omega) _,by omega,?_⟩
  have h₂ := (h₁.pow (e/f)).mul_left (r^(e%f))
  rwa [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h₂

private theorem lower_residue (hr : 1<r) (hf : 0<f)
    (hd : 0<d) (ht : d ≡ r^e [MOD r^f-1]) : r^(e%f) ≤ d := by
  obtain ⟨h₀,h₁,h₂⟩ := pow_residue (e:=e) hr hf
  by_contra! hh
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp (ht.trans h₂))
  omega

private theorem exact_residue (hr : 1<r) (hf : 0<f)
    (hd : 0<d) (hl : d<r^f) (ht : d ≡ r^e [MOD r^f-1]) : d=r^(e%f) := by
  have h₀ := lower_residue hr hf hd ht
  obtain ⟨h₁,_,h₂⟩ := pow_residue (e:=e) hr hf
  by_contra! hh
  have := Nat.le_of_dvd (show 0<d-r^(e%f) by omega)
    ((Nat.modEq_iff_dvd' h₀).mp (ht.trans h₂).symm)
  omega

theorem marker_lower (hr : 1<r) (hg : 0<g)
    (hu : a i=r^e) (hl : j < i) (hd : r^g-1 ∣ a j) :
    r^(e%g) ≤ a i-a j := by
  apply lower_residue hr hg (Nat.sub_pos_of_lt (increasing hl))
  have h₁ := (Nat.ModEq.refl (n:=r^g-1) (a i)).sub (increasing.monotone hl.le)
    (Nat.zero_le _) hd.modEq_zero_nat
  rw [Nat.sub_zero] at h₁
  rwa [←hu]

theorem marker_bound (hr : 1<r) (hg : 0<g)
    (hu : a i=r^e) (hl : j < i) (hd : r^g-1 ∣ a j)
    (hw : a i - a (i-k)=r^m) (hj : i-k≤j) :
    e%g ≤ m ∧ (e%g=m → i-k=j) := by
  have h₀ := marker_lower hr hg hu hl hd
  have h₁ := increasing.monotone hj
  refine ⟨(Nat.pow_le_pow_iff_right hr).mp (by omega),?_⟩
  intro hh
  rw [hh] at h₀
  by_contra! hh'
  have h₂ := increasing hl
  have := increasing (hj.lt_of_ne hh')
  omega

theorem strip (h : Tight n) (hp : p.Prime) (hq : q.Prime)
    (hd : p*q ∣ n) (ho : q<p) (hr : 1<r) (ha : a p=r^e) (hb : a q=r^f) :
    0<p%(q-1) ∧ a (p*q) - a (p*q-p%(q-1))=r^(e%f) := by
  obtain ⟨hq₀,_,hq₁⟩ := h.prime hq ((dvd_mul_left ..).trans hd)
  have hf : 0<f := by
    have : q ≤ a q := increasing.id_le q
    by_contra! hh
    rw [show f=0 by omega,pow_zero] at hb
    omega
  have hk₀ : 0<p%(q-1) := by
    by_contra! hh
    have h₀ : q-1∣p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp h₀ with hh'|hh' <;> omega
  have hk := Nat.mod_lt p (show 0<q-1 by omega)
  have hpq := Nat.le_mul_of_pos_left q hp.pos
  have hk₁ : q-1∣p*q-p%(q-1) := by
    refine ⟨p+p/(q-1),?_⟩
    have hv := Nat.mod_add_div p (q-1)
    have := Nat.le_mul_of_pos_right p hq.pos
    rw [mul_add,Nat.sub_mul,one_mul,mul_comm q p]
    omega
  refine ⟨hk₀,?_⟩
  have hl := increasing (show p*q-p%(q-1)<p*q by omega)
  apply exact_residue hr hf (by omega)
  · have h₀ := increasing (show (p-1)*q < p*q-p%(q-1) by rw [Nat.sub_mul,one_mul];omega)
    rw [h.last hp hd] at h₀
    rw [h.mul hd,(h.prime hp ((dvd_mul_right ..).trans hd)).2.2,add_mul,one_mul]
    omega
  · have h₀ := term_dvd hk₁
    rw [show a (q-1)=r^f-1 by omega] at h₀
    have h₁ := (Nat.ModEq.refl (n:=r^f-1) (a (p*q))).sub hl.le (Nat.zero_le _) h₀.modEq_zero_nat
    rw [Nat.sub_zero] at h₁
    apply h₁.trans
    rw [h.mul hd,ha,hb]
    have h₂ : r^f ≡ 1 [MOD r^f-1] := Nat.modEq_sub (pow_pos (show 0<r by omega) _)
    simpa using h₂.mul_left (r^e)

end A211384Reflect19
#print axioms A211384Reflect19.strip
#print axioms A211384Reflect19.marker_bound
