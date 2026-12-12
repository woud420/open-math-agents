import A211384Strict
import A211384Pairs
import A211384StreamSound
import A211384StreamBlocks

/-!
# Propagation of congruences in tight prime products

Under equality a(pq)=a(p)a(q), the interval from pq−p to pq
has value length a(p). If L divides q−1, then a(pL) divides
the left endpoint. A divisor d of any interior index is forbidden
as soon as gcd(a(d),a(pL)) ≥ a(p). A small certificate of such
divisors, one per residue class, makes q−1 divisible by a larger
modulus. The final divisibilities rule out equality.
-/

namespace A211384Propagation
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Strict
open A211384Table (lookup)

set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

structure Tight (p q : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hp3 : 3 ≤ p
  hpq : p < q
  hd : a p ∣ a q
  hprev : a (p-1) ∣ a q-1
  he : a p * a q = a (p*q)

theorem Tight.left {p q : ℕ} (h : Tight p q) : a (p*q-p) = a p * (a q-1) :=
  (product h.hp.one_lt h.hq (h.hp3.trans h.hpq.le) h.hd).2 h.he

theorem Tight.start {p q : ℕ} (h : Tight p q) : p-1 ∣ q-1 :=
  endpoint h.hp h.hp3 h.hq h.hpq h.hd h.hprev h.he

theorem Tight.short {p q L i d : ℕ} (h : Tight p q) (hL : L ∣ q-1)
    (hi : 0 < i) (hi' : i < p) (hd : d ∣ p*q-i) :
    (a (p*L)).gcd (a d) < a p := by
  have hpq : p < p*q := by
    simpa using Nat.mul_lt_mul_of_pos_left h.hq.one_lt h.hp.pos
  have hleft := increasing (show p*q-p < p*q-i by omega)
  have hright := increasing (show p*q-i < p*q by omega)
  have h1 := term_dvd (show p*L ∣ p*q-p by
    rw [show p*q-p=p*(q-1) by rw [Nat.mul_sub,mul_one]]; exact Nat.mul_dvd_mul_left p hL)
  have h2 := term_dvd hd
  have h3 := Nat.dvd_sub ((Nat.gcd_dvd_right (a (p*L)) _).trans h2)
    ((Nat.gcd_dvd_left _ _).trans h1)
  have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt hleft) h3
  have hw : a (p*q)=a (p*q-p)+a p := by
    rw [← h.he,h.left,Nat.mul_sub,mul_one]
    exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (positive _ h.hq.pos))).symm
  omega

private def ok (p L m t : ℕ) (w : ℕ × ℕ) : Prop :=
  let i := w.1
  let d := w.2
  0 < i ∧ i < p ∧ 0 < d ∧ d ≤ 62500 ∧ d ∣ L*m ∧ d ∣ p*(1+L*t)-i ∧
    lookup p ≤ (lookup (p*L)).gcd (lookup d)

private instance (p L m t : ℕ) (w : ℕ × ℕ) : Decidable (ok p L m t w) := by
  unfold ok
  infer_instance

def Certificate (p L m : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  p ≤ 62500 ∧ p*L ≤ 62500 ∧ 0 < L ∧ 1 < m ∧ m ≤ p ∧
    ∀ t : Fin m, t.val=0 ∨ m ∣ 1 + L*t.val ∨ ok p L m t.val (w[t.val]?.getD (0,0))

instance (p L m : ℕ) (w : List (ℕ × ℕ)) : Decidable (Certificate p L m w) := by
  unfold Certificate
  infer_instance

theorem Tight.propagate {p q L m : ℕ} (h : Tight p q) (hL : L ∣ q-1)
    (w : List (ℕ × ℕ)) (hcert : Certificate p L m w) : L*m ∣ q-1 := by
  obtain ⟨hpmax,hLmax,hL0,hm1,hmp,hcert⟩ := hcert
  obtain ⟨u,hu⟩ := hL
  let t := u%m
  let k := u/m
  have hu' : u = t+m*k := (Nat.mod_add_div _ _).symm
  have hq1 : 1 < q := h.hq.one_lt
  have he : q = 1 + L*t + (L*m)*k := by
    have hq : q = 1 + L*u := by omega
    rw [hq,hu']; ring
  have ht : t < m := Nat.mod_lt _ (by omega)
  rcases hcert ⟨t,ht⟩ with h0|hd|hw
  · change t=0 at h0
    rw [hu,hu',h0,zero_add,← mul_assoc]
    exact dvd_mul_right ..
  · have hmq : m ∣ q := by
      rw [he]
      exact dvd_add hd ((dvd_mul_left m L).trans (dvd_mul_right ..))
    have := h.hpq
    rcases (Nat.dvd_prime h.hq).mp hmq with h'|h' <;> omega
  let v := w[t]?.getD (0,0)
  let i := v.1
  let d := v.2
  change 0 < i ∧ i < p ∧ 0 < d ∧ d ≤ 62500 ∧ d ∣ L*m ∧ d ∣ p*(1+L*t)-i ∧
    lookup p ≤ (lookup (p*L)).gcd (lookup d) at hw
  obtain ⟨hi,hi',hd0,hdmax,hdL,hd,hg⟩ := hw
  have h0 : i ≤ p*(1+L*t) := hi'.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd' : d ∣ p*q-i := by
    rw [he,mul_add p (1+L*t),show p*(1+L*t)+p*(L*m*k)-i=p*(1+L*t)-i+p*(L*m*k) by omega]
    exact dvd_add hd ((hdL.trans (dvd_mul_right ..)).trans (dvd_mul_left ..))
  have hpp := h.hp.pos
  rw [(A211384Pairs.prefix_exact _ hpp hpmax).1,
    (A211384Pairs.prefix_exact _ (Nat.mul_pos hpp hL0) hLmax).1,
    (A211384Pairs.prefix_exact _ hd0 hdmax).1] at hg
  exact False.elim ((h.short ⟨u,hu⟩ hi hi' hd').not_ge hg)

theorem Tight.finish {p q L d r : ℕ} (h : Tight p q) (hL : L ∣ q-1) (hr : 1 < r)
    (hd : d ∣ p*L) (hprev : r ∣ a p) (hnext : a p*r ∣ a d) : False := by
  have he : p*L ∣ p*q-p := by
    rw [show p*q-p=p*(q-1) by rw [Nat.mul_sub,mul_one]]
    exact Nat.mul_dvd_mul_left p hL
  have hx := hnext.trans (term_dvd (hd.trans he))
  rw [h.left] at hx
  have hh := Nat.dvd_of_mul_dvd_mul_left (positive p h.hp.pos) hx
  have hh' := Nat.dvd_sub (hprev.trans h.hd) hh
  have hv := positive q h.hq.pos
  rw [show a q - (a q-1)=1 by omega] at hh'
  exact hr.ne' (Nat.dvd_one.mp hh')

private theorem bounded_finish {p q L d r : ℕ} (h : Tight p q) (hL : L ∣ q-1)
    (hc : p ≤ 62500 ∧ 0 < d ∧ d ≤ 62500 ∧ 1 < r ∧ d ∣ p*L ∧ r ∣ lookup p ∧
      lookup p * r ∣ lookup d) : False := by
  obtain ⟨hp,hd,hd',hr,hdL,hrp,hrd⟩ := hc
  rw [(A211384Pairs.prefix_exact _ h.hp.pos hp).1] at hrp hrd
  rw [(A211384Pairs.prefix_exact _ hd hd').1] at hrd
  exact h.finish hL hr hdL hrp hrd

theorem tight17 {q : ℕ} (h : Tight 17 q) : False := by
  have h16 : 16 ∣ q-1 := h.start
  have h48 : 48 ∣ q-1 := h.propagate (m:=3) h16
    [(0,0),(1,48),(0,0)] (by decide +kernel)
  have h96 : 96 ∣ q-1 := h.propagate (m:=2) h48
    [(0,0),(1,32)] (by decide +kernel)
  have h480 : 480 ∣ q-1 := h.propagate (m:=5) h96
    [(0,0),(9,40),(1,80),(13,20),(0,0)] (by decide +kernel)
  have h3360 : 3360 ∣ q-1 := h.propagate (m:=7) h480
    [(0,0),(1,112),(13,28),(11,42),(2,105),(0,0),(5,84)] (by decide +kernel)
  have h36960 : 36960 ∣ q-1 := h.propagate (m:=11) h3360
    [(0,0),(3,154),(0,0),(8,33),(5,132),(2,165),(10,77),(7,110),(15,22),(1,176),(9,88)] (by decide +kernel)
  exact bounded_finish (d:=39270) (r:=73) h h36960 (by decide +kernel)

theorem tight19 {q : ℕ} (h : Tight 19 q) : False := by
  have h18 : 18 ∣ q-1 := h.start
  have h36 : 36 ∣ q-1 := h.propagate (m:=2) h18
    [(0,0),(1,36)] (by decide +kernel)
  have h252 : 252 ∣ q-1 := h.propagate (m:=7) h36
    [(0,0),(3,28),(1,126),(13,42),(4,21),(16,21),(0,0)] (by decide +kernel)
  exact bounded_finish (d:=133) (r:=11) h h252 (by decide +kernel)

theorem tight31 {q : ℕ} (h : Tight 31 q) : False := by
  have h30 : 30 ∣ q-1 := h.start
  have h390 : 390 ∣ q-1 := h.propagate (m:=13) h30
    [(0,0),(25,78),(6,65),(0,0),(7,78),(1,390),(21,130),(28,39),(22,39),(16,195),(10,39),(4,39),(11,130)] (by decide +kernel)
  have h2730 : 2730 ∣ q-1 := h.propagate (m:=7) h390
    [(0,0),(11,70),(5,182),(6,35),(0,0),(1,210),(16,105)] (by decide +kernel)
  exact bounded_finish (d:=42315) (r:=337) h h2730 (by decide +kernel)

theorem tight29 {q : ℕ} (h : Tight 29 q) : 7392 ∣ q-1 := by
  have h28 : 28 ∣ q-1 := h.start
  have h84 : 84 ∣ q-1 := h.propagate (m:=3) h28
    [(0,0),(1,84),(0,0)] (by decide +kernel)
  have h168 : 168 ∣ q-1 := h.propagate (m:=2) h84
    [(0,0),(1,56)] (by decide +kernel)
  have h336 : 336 ∣ q-1 := h.propagate (m:=2) h168
    [(0,0),(5,48)] (by decide +kernel)
  have h672 : 672 ∣ q-1 := h.propagate (m:=2) h336
    [(0,0),(13,32)] (by decide +kernel)
  have h7392 : 7392 ∣ q-1 := h.propagate (m:=11) h672
    [(0,0),(14,33),(21,88),(17,132),(2,33),(9,44),(5,264),(1,308),(8,231),(15,154),(0,0)] (by decide +kernel)
  exact h7392

section Stream
open A211384Stream

private theorem earlier (n : ℕ) (hn : 0 < n) (hu : n ≤ 125000) :
    A211384Stream.lookup n = a n := by
  refine (prefix_sound ?_ prefix125 n hn hu).1
  intro m hm hm'
  rw [A211384Stream.lookup,if_pos hm']
  exact (A211384Pairs.prefix_exact m hm hm').1

private theorem seed_eq (i : ℕ) (hi : i ≤ 250) :
    seed i = a (125000+500*i) := by
  have cut (m : ℕ) (hm : i ≤ m) (h : sequence hint A211384Stream.lookup seed 0 m = true) :
      sequence hint A211384Stream.lookup seed 0 i = true := by
    induction m with
    | zero => rwa [show i = 0 by omega]
    | succ m ih =>
      by_cases he : i = m+1
      · rwa [he]
      rw [A211384Stream.sequence,Bool.and_eq_true] at h
      exact ih (by omega) h.1
  exact (sequence_sound earlier (seed_zero.trans (earlier _ (by decide) le_rfl))
    hi (cut 250 hi segment50)).1

private def term := advance hint A211384Stream.lookup (125000+500*178) (seed 178) 368

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem high : a 29*313 ∣ a 214368 := by
  have h : term ≠ 0 ∧ A211384Table.lookup 29*313 ∣ term := by decide +kernel
  have he : term = a 214368 :=
    (advance_sound earlier (by decide) (by decide) (seed_eq 178 (by decide)) h.1).1
  rw [← he,← (A211384Pairs.prefix_exact 29 (by decide) (by decide)).1]
  exact h.2

end Stream

theorem tight29_impossible {q : ℕ} (h : Tight 29 q) : False := by
  refine h.finish (tight29 h) (by decide : 1 < 313)
    (by decide : 214368 ∣ 29 * 7392) ?_ high
  rw [← (A211384Pairs.prefix_exact 29 (by decide) (by decide)).1]
  decide +kernel

/-- A series of interior divisibilities can force a value gap beyond a(p)
even when no single one of the moduli is that large. -/
private def walk (p L m t C j x : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (lookup p ≤ x)
  | (i,d) :: rest =>
    let M := C.gcd (lookup d)
    decide (j < i ∧ i < p ∧ 0 < d ∧ d ≤ 62500 ∧ d ∣ L*m ∧ d ∣ p*(1+L*t)-i ∧
      0 < M ∧ x < lookup p) &&
    walk p L m t C i (x+1+(lookup p-(x+1))%M) rest

private theorem walk_sound {p q L m t C j x : ℕ} {rest : List (ℕ × ℕ)}
    (h : Tight p q) (hp : p ≤ 62500) (hc : C ∣ a (p*q-p))
    (ht : ∃ k : ℕ, q = 1+L*t+L*m*k)
    (hw : walk p L m t C j x rest = true) (hj : j < p)
    (hx : x + a (p*q-j) ≤ a (p*q)) : False := by
  have hpp := (A211384Pairs.prefix_exact _ h.hp.pos hp).1
  have hpq : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left h.hq.one_lt h.hp.pos
  have he : a (p*q)=a (p*q-p)+a p := by
    rw [← h.he,h.left,Nat.mul_sub,mul_one]
    exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (positive _ h.hq.pos))).symm
  induction rest generalizing j x with
  | nil =>
    rw [walk,decide_eq_true_eq,hpp] at hw
    have := increasing (show p*q-p < p*q-j by omega)
    omega
  | cons w rest ih =>
    obtain ⟨i,d⟩ := w
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨hji,hip,hd0,hdm,hdL,hd,hM,hx0⟩,hw⟩ := hw
    apply ih hw hip
    obtain ⟨k,hk⟩ := ht
    have h0 : i ≤ p*(1+L*t) := hip.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : d ∣ p*q-i := by
      rw [hk,mul_add p (1+L*t),show p*(1+L*t)+p*(L*m*k)-i=p*(1+L*t)-i+p*(L*m*k) by omega]
      exact dvd_add hd ((hdL.trans (dvd_mul_right ..)).trans (dvd_mul_left ..))
    let M := C.gcd (lookup d)
    let D := a (p*q)-a (p*q-i)
    have hlt := increasing (show p*q-i < p*q-j by omega)
    have hgt := increasing (show p*q-p < p*q-i by omega)
    have hD : 0 < D ∧ D < lookup p ∧ x+1 ≤ D := by unfold D; omega
    have hm : M ∣ lookup p-D := by
      rw [hpp,show a p-D = a (p*q-i)-a (p*q-p) by unfold D; omega]
      apply Nat.dvd_sub _ ((Nat.gcd_dvd_left _ _).trans hc)
      apply (Nat.gcd_dvd_right _ _).trans
      rw [(A211384Pairs.prefix_exact _ hd0 hdm).1]
      exact term_dvd hd'
    have hmod : (lookup p-(x+1))%M = (D-(x+1))%M := by
      have hm' := (Nat.modEq_iff_dvd' (show D-(x+1) ≤ lookup p-(x+1) by omega)).mpr
        (show M ∣ lookup p-(x+1)-(D-(x+1)) by
          rw [show lookup p-(x+1)-(D-(x+1))=lookup p-D by omega]
          exact hm)
      exact hm'.symm
    change x+1+(lookup p-(x+1))%M + a (p*q-i) ≤ a (p*q)
    rw [hmod]
    have hle := Nat.mod_le (D-(x+1)) M
    unfold D at *
    omega

private theorem advance {p q L m C : ℕ} (h : Tight p q) (hL : L ∣ q-1)
    (hc : C ∣ a (p*q-p)) (W : List (List (ℕ × ℕ)))
    (hcert : p ≤ 62500 ∧ 1 < m ∧ m ≤ p ∧
      ∀ t : Fin m, t.val = 0 ∨ m ∣ 1+L*t.val ∨
      walk p L m t.val C 0 0 (W[t.val]?.getD []) = true) :
    L*m ∣ q-1 := by
  obtain ⟨hpmax,hm1,hmp,hcert⟩ := hcert
  obtain ⟨u,hu⟩ := hL
  let t := u%m
  let k := u/m
  have hu' : u = t+m*k := (Nat.mod_add_div _ _).symm
  have hq1 : 1 < q := h.hq.one_lt
  have he : q = 1 + L*t + (L*m)*k := by
    have hq : q = 1 + L*u := by omega
    rw [hq,hu']; ring
  have ht : t < m := Nat.mod_lt _ (by omega)
  rcases hcert ⟨t,ht⟩ with h0|hd|hw
  · change t=0 at h0
    rw [hu,hu',h0,zero_add,← mul_assoc]
    exact dvd_mul_right ..
  · have hmq : m ∣ q := by
      rw [he]
      exact dvd_add hd ((dvd_mul_left m L).trans (dvd_mul_right ..))
    have := h.hpq
    rcases (Nat.dvd_prime h.hq).mp hmq with h'|h' <;> omega
  exact False.elim (walk_sound h hpmax hc ⟨k,he⟩ hw h.hp.pos (by simp))

private theorem cap {p q L : ℕ} (h : Tight p q) (hL : L ∣ q-1) (hle : p*L ≤ 62500)
    (hl : 0 < L) :
    lookup (p*L) ∣ a (p*q-p) := by
  rw [(A211384Pairs.prefix_exact _ (Nat.mul_pos h.hp.pos hl) hle).1]
  apply term_dvd
  rw [show p*q-p=p*(q-1) by rw [Nat.mul_sub,mul_one]]
  exact Nat.mul_dvd_mul_left p hL

private theorem c23 {q u M : ℕ} (h : Tight 23 q) (hu : a q = 199^u)
    (hm : M ∣ a (23*q-23)) (hc : M.Coprime 199) :
    M ∣ 199^u-1 := by
  have h23 : a 23=199 := by
    rw [← (A211384Pairs.prefix_exact 23 (by decide) (by decide)).1]
    decide +kernel
  rw [h.left,h23,hu] at hm
  exact hc.dvd_of_dvd_mul_left hm

private theorem convert23 {u D E k : ℕ} (hd : D ∣ 199^u-1)
    (h : 0 < k ∧ D ∣ 199^k-1 ∧ E ∣ 199^k-1 ∧
      ∀ t : Fin k, 0 < t.val → ¬ D ∣ 199^t.val-1) :
    E ∣ 199^u-1 := by
  obtain ⟨hk,hkD,hkE,hkmin⟩ := h
  have hm : D ∣ (199^u-1)%(199^k-1) := Nat.dvd_mod_iff hkD |>.mpr hd
  rw [Nat.pow_sub_one_mod_pow_sub_one] at hm
  have hdiv : k ∣ u := Nat.dvd_of_mod_eq_zero (by
    by_contra hne
    exact hkmin ⟨u%k,Nat.mod_lt u hk⟩ (Nat.pos_of_ne_zero hne) hm)
  exact hkE.trans (Nat.pow_sub_one_dvd_pow_sub_one _ hdiv)

theorem tight23 {q u : ℕ} (h : Tight 23 q) (hu : a q = 199^u) : False := by
  have h22 : 22 ∣ q-1 := h.start
  have h66 : 66 ∣ q-1 := h.propagate (m:=3) h22
    [(0,0),(1,66),(0,0)] (by decide +kernel)
  have hC := cap h h66 (by decide) (by decide)
  have h5 : 5 ∣ a (23*q-23) := by
    have h8 := c23 h hu ((by decide +kernel : 8 ∣ lookup (23*66)).trans hC) (by decide)
    have hd := convert23 (k:=2) (E:=5) h8 (by decide +kernel)
    rw [h.left,hu]
    exact dvd_mul_of_dvd_right hd _
  have h132 : 132 ∣ q-1 := advance h h66 (m:=2)
    ((show Nat.Coprime 5 (lookup (23*66)) by decide +kernel).mul_dvd_of_dvd_of_dvd h5 hC)
    [[],[(1,44)]] (by decide +kernel)
  have h264 : 264 ∣ q-1 := h.propagate (m:=2) h132 [(0,0),(11,24)] (by decide +kernel)
  have h1320 : 1320 ∣ q-1 := advance h h264 (m:=5) (cap h h264 (by decide) (by decide))
    [[],[],[(7,40)],[(5,6),(11,12),(14,15),(19,20)],[(1,110)]] (by decide +kernel)
  have hC' := cap h h1320 (by decide) (by decide)
  have h73 : 73 ∣ a (23*q-23) := by
    have hD := c23 h hu ((by decide +kernel : 64*81 ∣ lookup (23*1320)).trans hC') (by decide)
    have hd := convert23 (k:=72) (E:=73) hD (by decide +kernel)
    rw [h.left,hu]
    exact dvd_mul_of_dvd_right hd _
  have h22440 : 22440 ∣ q-1 := advance h h1320 (m:=17)
    ((show Nat.Coprime 73 (lookup (23*1320)) by decide +kernel).mul_dvd_of_dvd_of_dvd h73 hC')
    [[],[(21,34)],[(2,51)],[],[(15,136)],[(13,170)],[(11,204)],[(9,34)],[(7,136)],[(5,102)],
      [(3,340)],[(1,374)],[(3,20),(7,8),(8,15),(16,17)],[(14,51)],[(12,187)],
      [(3,20),(7,8),(8,15),(10,17)],[(8,255)]] (by decide +kernel)
  exact bounded_finish (d:=5865) (r:=199) h h22440 (by decide +kernel)

private theorem common {n p q r : ℕ} (hn : IsPrimePow (a n)) (hp : p ∣ n) (hq : q ∣ n)
    (hr : r.Prime) (hrp : r ∣ a p) : ∃ t : ℕ, a q = r^t := by
  obtain ⟨b,s,hb,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  have hb' := hr.dvd_of_dvd_pow (show r ∣ b^s by rw [he]; exact hrp.trans (term_dvd hp))
  have heq := (Nat.prime_dvd_prime_iff_eq hr hb).mp hb'
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hb).mp (show a q ∣ b^s by rw [he]; exact term_dvd hq)
  exact ⟨t,by rwa [heq]⟩

private theorem force {p q b t : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p)
    (hpq : p < q) (he : a p=b) (he' : a q=b^t) (h : ¬ Tight p q) :
    a p * a q < a (p*q) := by
  have ht : t ≠ 0 := by
    intro h0
    rw [h0,pow_zero] at he'
    have : q ≤ a q := increasing.id_le q
    omega
  have hd : a p ∣ a q := by rw [he,he']; exact dvd_pow_self b ht
  have hprev : a (p-1) ∣ a q-1 := by
    have h' := OMA.A211384.prime_increment p hp3 hp
    rw [show a (p-1) = b-1 by omega,he']
    simpa using Nat.pow_sub_one_dvd_pow_sub_one b (one_dvd t)
  exact lt_of_le_of_ne (product hp.one_lt hq (by omega) hd).1
    (fun hEq => h ⟨hp,hq,hp3,hpq,hd,hprev,hEq⟩)

private theorem odd_shift {b t q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hb : (b:ZMod 3) = -1) (he : a q = b^t) : ∃ k : ℕ, a q = (b^2)^k := by
  have hq' := OMA.A211384.prime_increment _ hq3 hq
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd
    (show 2 ∣ q-1 by obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega); omega))
  rcases Nat.even_or_odd t with ⟨k,hk⟩|ho
  · exact ⟨k,by rw [he,hk,← two_mul,pow_mul]⟩
  have hm : 1 ≡ b^t [MOD 3] := (Nat.modEq_iff_dvd'
    (by omega : 1 ≤ b^t)).mpr (by rw [← he,hq',Nat.add_sub_cancel]; exact h3)
  have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  rw [Nat.cast_one,Nat.cast_pow,hb,ho.neg_pow,one_pow] at hv
  exact False.elim ((by decide : (1:ZMod 3) ≠ -1) hv)

private theorem different {n p u v : ℕ} (hn : IsPrimePow (a n)) (hp : p ∣ n)
    (hu : u.Prime) (hv : v.Prime) (hu' : u ∣ a p) (hv' : v ∣ a p) (hne : u ≠ v) : False := by
  obtain ⟨t,ht⟩ := common hn hp hp hu hu'
  rw [ht] at hv'
  exact hne ((Nat.prime_dvd_prime_iff_eq hv hu).mp (hv.dvd_of_dvd_pow hv')).symm

/-- Every pair of odd prime divisors with smaller one in [5,40]
has a strict product gap, with no upper bound on q or n. -/
theorem strict {n p q : ℕ} (hn : IsPrimePow (a n)) (hp : p.Prime) (hq : q.Prime)
    (hpd : p ∣ n) (hqd : q ∣ n) (hpq : p < q) (hp5 : 5 ≤ p) (hp40 : p ≤ 40) :
    a p * a q < a (p*q) := by
  have h : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 := by
    have h' : ∀ i : Fin 41, i.val.Prime → 5 ≤ i.val →
        i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨
        i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
    exact h' ⟨p,by omega⟩ hp hp5
  have hval (v b : ℕ) (hv : 0 < v) (h1 : v ≤ 62500) (h2 : lookup v = b) : a v = b :=
    (A211384Pairs.prefix_exact v hv h1).1.symm.trans h2
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have he := hval 5 7 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd Nat.prime_seven (by rw [he])
    rw [he]
    exact five hq hpq ht
  · have he := hval 7 13 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd (by decide : Nat.Prime 13) (by rw [he])
    rw [he]
    exact seven hq hpq ht
  · have he := hval 11 22 (by decide) (by decide) (by decide +kernel)
    exact False.elim (different hn hpd Nat.prime_two (by decide : Nat.Prime 11)
      (by rw [he]; decide) (by rw [he]; decide) (by decide))
  · have he := hval 13 25 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd Nat.prime_five (by rw [he]; decide)
    rw [he]
    exact thirteen hq hpq ht
  · have he := hval 17 73 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd (by decide : Nat.Prime 73) (by rw [he])
    exact force hp hq (by decide) hpq he ht tight17
  · have he := hval 19 (11^2) (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd (by decide : Nat.Prime 11) (by rw [he]; decide)
    obtain ⟨k,hk⟩ := odd_shift hq (by omega) (by decide : ((11:ℕ):ZMod 3) = -1) ht
    exact force hp hq (by decide) hpq he hk tight19
  · have he := hval 23 199 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd (by decide : Nat.Prime 199) (by rw [he])
    exact force hp hq (by decide) hpq he ht (fun h => tight23 h ht)
  · have he := hval 29 313 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd (by decide : Nat.Prime 313) (by rw [he])
    exact force hp hq (by decide) hpq he ht tight29_impossible
  · have he := hval 31 337 (by decide) (by decide) (by decide +kernel)
    obtain ⟨t,ht⟩ := common hn hpd hqd (by decide : Nat.Prime 337) (by rw [he])
    exact force hp hq (by decide) hpq he ht tight31
  · have he := hval 37 481 (by decide) (by decide) (by decide +kernel)
    exact False.elim (different hn hpd (by decide : Nat.Prime 13) (by decide : Nat.Prime 37)
      (by rw [he]; decide) (by rw [he]; decide) (by decide))

end A211384Propagation
