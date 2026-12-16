import A211384GlobalPair137

/-!
# Odd indices with term coprime to six and a 262-smooth neighbour

A factor tree keeps a prime q after selecting p only if a(pq) is coprime to six.
Outside the specified exceptions, each remaining node must
supply a pair of divisor terms that are not coprime.
-/
namespace A211384Universal.OddEven
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth
set_option maxRecDepth 48000
set_option maxHeartbeats 240000000

def available (d : ℕ) := if 0<d ∧ d≤2500000 then (table5 d).gcd 6 == 1 else true

def primes : List ℕ :=
  [5,7,13,17,19,23,29,31,37,41,43,47,
    53,59,61,67,73,79,89,97,101,103,109,113,
    127,137,139,149,151,157,163,167,173,181,191,193,
    197,199,211,223,227,229,233,239,241,251,257]

private theorem cover : ((List.range 263).all fun p =>
    !A211384GreedyTable.prime p || !available p || primes.contains p)=true := by
  decide +kernel

def clashes : List (ℕ × ℕ) :=
  [(103,213000),(173,68554),(197,145796),(199,1522698),(211,11),(211,518),
    (211,1576),(211,51653),(211,85768),(229,388),(229,513),(233,5),
    (2209,5124),(2209,11781),(5329,5),(5329,974728),(7289,7),(23843,5),
    (29143,41870),(29143,541574),(29747,12036),(32617,5),(32899,1109378),(34579,256),
    (52961,516),(52961,6794),(54289,5),(142037,0),(173761,0),(183427,0),
    (205379,136202),(328879,0),(338963,0),(342113,0),(393353,0),(492607,0),
    (629693,0),(692677,0),(1141981,0),(1152457,0),(1291109,5),(1378213,0),
    (2056877,0),(2272189,0),(2289731,0),(2376833,89093)]

private theorem sound : (clashes.all fun (d,q) =>
    decide (0<d ∧ d≤2500000 ∧ q≤2500000) &&
      (table5 d).gcd (if q==0 then 6 else table5 q) != 1)=true := by
  decide +kernel

private def hard (n : ℕ) : Bool :=
  let y := n / n.gcd ((Nat.factorial 262)^8)
  y != 1 && y.gcd (Nat.factorial 262) == 1

def checked (e o : ℕ) : Bool :=
  hard o || clashes.any fun (d,q) => e%d == 0 && (q==0 || o%q == 0)

def accepted (m : ℕ) : Bool :=
  decide (m<5000000) || m==193^4 || m==197^3 ||
    (checked m (m+1) && checked m (m-1))

def repeated : List ℕ := [47,59,73,109,127,193,197,211,229,233]

def cuts : List ℕ := [5^3,13^3,19^4,23^3,29^4,37^4,53^3,101^3,103^3]

private theorem cuts_ok : (cuts.all fun d => !available d)=true := by decide +kernel

def stop (m : ℕ) : Bool :=
  cuts.any (fun d => m%d == 0) ||
    (decide (2^100≤m) && repeated.any (fun p => m%(p^5) == 0))

def tree : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | t+1,x,ps => stop x || !available x ||
      (accepted x && ps.all fun p =>
        tree t (x*p) (ps.filter fun q => decide (p≤q) && available (p*q)))

theorem tree_ok : tree 40 1 primes=true := by decide +kernel


variable {e o m d i j t : ℕ}

private theorem hard_not_smooth {n : ℕ} (h : hard n=true) (hs : Smooth 262 n) : False := by
  simp only [hard,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1
  have hu := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hu)
  exact hp.not_dvd_one (h.2 ▸ h₁)

theorem available_of_dvd (ha : (a m).Coprime 6)
    (hd : d∣m) : available d=true := by
  unfold available
  split
  next h =>
    rw [table_eq _ (by omega) (by omega)]
    simp only [beq_iff_eq]
    exact (ha.of_dvd_left (term_dvd hd)).gcd_eq_one
  rfl

theorem checked_false (ha : (a e).Coprime 6) (hc : (a e).Coprime (a o))
    (hs : Smooth 262 o) (h : checked e o=true) : False := by
  simp only [checked,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨d,q⟩,hd,h₁,h₂⟩ := h.resolve_left (fun h => hard_not_smooth h hs)
  have hg := List.all_eq_true.mp sound (d,q) hd
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hg
  obtain ⟨⟨hd₁,hd₂,hq⟩,hg⟩ := hg
  rw [table_eq _ hd₁ hd₂] at hg
  have h₃ := term_dvd (Nat.dvd_of_mod_eq_zero h₁)
  split at hg
  · exact hg (ha.of_dvd_left h₃).gcd_eq_one
  next hq' =>
    simp only [beq_iff_eq] at hq'
    rw [table_eq _ (by omega) hq] at hg
    exact hg ((hc.of_dvd_left h₃).of_dvd_right
      (term_dvd (Nat.dvd_of_mod_eq_zero (h₂.resolve_left hq')))).gcd_eq_one

theorem tree_sound {ps : List ℕ}
    (h : tree t i ps=true) (hm : i*j=m) (hj : 0<j)
    (hs : ∀ d, d∣m → stop d=false)
    (hf : ∀ p : ℕ, p.Prime → p∣j → p∈ps)
    (hv : ∀ d, d∣m → available d=true) : accepted m=true := by
  induction t generalizing ps i j with
  | zero => simp [tree] at h
  | succ t ih =>
    rw [tree, hv i ⟨j,hm.symm⟩, hs i ⟨j,hm.symm⟩] at h
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    by_cases he : j=1
    · rw [←hm,he,mul_one]; exact h.1
    let p := j.minFac
    have hp : p.Prime := Nat.minFac_prime he
    have hd : p∣j := Nat.minFac_dvd j
    obtain ⟨r,hr⟩ := hd
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<p*r)
    have h₁ := List.all_eq_true.mp h.2 p (hf p hp ⟨r,hr⟩)
    refine ih h₁ (by rw [mul_assoc,←hr,hm]) hr' ?_
    intro q hq hq'
    have hd' : q∣j := hq'.trans (hr.symm ▸ dvd_mul_left r p)
    refine List.mem_filter.mpr ⟨hf q hq hd',(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true (Nat.minFac_le_of_dvd hq.two_le hd'),hv _ ?_⟩⟩
    rw [←hm,hr]
    exact (Nat.mul_dvd_mul_left _ hq').trans (dvd_mul_left ..)


theorem large_odd (hl : 5000000≤e) (ha : (a e).Coprime 6)
    (hc : (a e).Coprime (a o)) (hi : e+1=o ∨ o+1=e)
    (hs : Smooth 262 e) (ho : Smooth 262 o) :
    e=193^4 ∨ e=197^3 ∨ (2^100 ≤ e ∧ ∃ p∈repeated, p^5∣e) := by
  let m := e
  change (a m).Coprime 6 at ha
  by_contra hb
  have hv {d} (hd : d∣m) := available_of_dvd ha hd
  have hf (p : ℕ) (hp : p.Prime) (hd : p∣m) : p∈primes := by
    have h := hs p hp hd
    have h₁ := List.all_eq_true.mp cover p (List.mem_range.mpr (by omega))
    rw [(A211384GreedyTable.prime_iff (by omega)).mpr hp,hv hd] at h₁
    simpa using h₁
  have hstop (d : ℕ) (hd : d∣m) : stop d=false := by
    rw [←Bool.not_eq_true]
    simp only [stop,Bool.or_eq_true,List.any_eq_true,beq_iff_eq,Bool.and_eq_true,
      decide_eq_true_eq]
    rintro (⟨v,hv',h⟩|⟨hl',p,hp,h⟩)
    · have hx := List.all_eq_true.mp cuts_ok v hv'
      rw [hv ((Nat.dvd_of_mod_eq_zero h).trans hd)] at hx
      contradiction
    have h₀ := hl'.trans (Nat.le_of_dvd (by omega : 0<m) hd)
    exact hb (.inr (.inr ⟨h₀,p,hp,(Nat.dvd_of_mod_eq_zero h).trans hd⟩))
  have h := tree_sound tree_ok (one_mul m) (by omega) hstop hf (fun _ hd => hv hd)
  simp only [accepted,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
  have h₀ : m≠193^4 := fun h => hb (.inl h)
  have h₀' : m≠197^3 := fun h => hb (.inr (.inl h))
  simp only [beq_iff_eq] at h
  obtain ⟨h₁,h₂⟩ := h.resolve_left (not_or.mpr ⟨not_or.mpr ⟨hl.not_gt,h₀⟩,h₀'⟩)
  simp only [m] at h₁ h₂
  apply checked_false (e:=e) ha hc ho
  rcases hi with hi|hi
  · rwa [←hi]
  rw [←hi] at h₂ ⊢
  simpa using h₂

end A211384Universal.OddEven
#print axioms A211384Universal.OddEven.large_odd
