import A211384GlobalPair137

/-!
# Odd terms at even indices and an 810-smooth neighbour

A factor tree keeps a prime q after selecting p only if a(2pq) is odd.
Every node not immediately ruled out by size, parity or smoothness must
supply a pair of divisor terms that are not coprime.
-/
namespace A211384Universal.EvenOdd
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth
set_option maxRecDepth 48000
set_option maxHeartbeats 240000000

def available (d : ℕ) := if 0<d ∧ d≤1250000 then table5 (2*d)%2 != 0 else true

def primes : List ℕ :=
  [5,7,13,41,43,47,53,61,67,73,89,101,
    103,149,167,173,181,191,197,241,251,271,277,283,
    293,317,349,353,359,373,397,401,419,431,433,439,
    449,457,463,467,491,521,523,547,557,563,569,577,
    601,607,613,619,631,641,643,647,673,677,683,709,
    727,733,751,757,761,769,773,787]

private theorem cover : ((List.range 811).all fun p =>
    !A211384GreedyTable.prime p || !available p || primes.contains p)=true := by
  decide +kernel

def clashes : List (ℕ × ℕ) :=
  [(2,133),(2,135),(2,141),(2,259),(2,385),(2,393),
    (2,453),(2,845),(2,897),(2,901),(2,905),(2,1027),
    (2,1035),(2,1281),(2,1415),(2,1419),(2,1857),(2,2055),
    (2,2307),(2,2505),(2,2723),(2,3971),(2,4037),(2,4223),
    (2,4367),(2,5121),(2,5635),(2,5829),(2,6017),(2,7557),
    (2,7689),(2,8321),(2,9291),(2,9345),(2,12035),(2,13185),
    (2,14275),(2,15563),(2,16227),(2,16833),(2,18945),(2,19109),
    (2,22019),(2,23937),(2,24139),(2,27713),(2,27777),(2,30257),
    (2,31363),(2,31623),(2,33155),(2,34633),(2,35457),(2,37383),
    (2,38179),(2,44037),(2,46593),(2,48837),(2,49797),(2,52359),
    (2,58115),(2,59653),(2,63873),(2,66597),(2,66693),(2,81733),
    (2,85761),(2,95495),(2,113421),(2,123783),(2,129091),(2,129409),
    (2,129537),(2,140737),(2,159493),(2,162305),(2,176987),(2,183305),
    (2,213313),(2,215987),(2,223401),(2,223745),(2,226171),(2,227341),
    (2,232613),(2,243065),(2,249461),(2,282223),(2,313431),(2,322307),
    (2,324409),(2,357193),(2,387585),(2,421383),(2,427141),(2,435333),
    (2,475009),(2,501411),(2,506051),(2,531781),(2,569571),(2,607745),
    (2,650433),(2,664003),(2,747009),(2,764487),(2,826503),(2,876033),
    (2,899073),(2,919681),(2,942485),(2,955527),(2,987073),(2,1001217),
    (2,1057863),(2,1276363),(2,1434237),(2,1486605),(2,1599393),(2,1615361),
    (2,1773121),(2,1950437),(2,2041931),(2,2367105),(2,2401281),(29093,137789),
    (73954,685121),(382157,0),(704969,0),(1230413,0),(1738483,0),(1788367,0)]

private theorem sound : (clashes.all fun (d,q) =>
    decide (0<d ∧ d≤2500000 ∧ q≤2500000) &&
      (table5 d).gcd (if q==0 then 2 else table5 q) != 1)=true := by
  decide +kernel

private def hard (n : ℕ) : Bool :=
  let y := n / n.gcd ((Nat.factorial 810)^6)
  y != 1 && y.gcd (Nat.factorial 810) == 1

def checked (e o : ℕ) : Bool :=
  hard o || clashes.any fun (d,q) => e%d == 0 && (q==0 || o%q == 0)

def accepted (m : ℕ) : Bool :=
  decide (2*m<5000000) || (checked (2*m) (2*m+1) && checked (2*m) (2*m-1))

def repeated : List ℕ := [47,167,277,283,317,419,431,463,569,673,787]

def cuts : List ℕ := [13^3,89^3,101^3]

private theorem cuts_ok : (cuts.all fun d => !available d)=true := by decide +kernel

def stop (m : ℕ) : Bool :=
  cuts.any (fun d => m%d == 0) ||
    (decide (2^127≤m) && repeated.any (fun p => m%(p^12) == 0))

def tree : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | t+1,x,ps => stop x || !available x ||
      (accepted x && ps.all fun p =>
        tree t (x*p) (ps.filter fun q => decide (p≤q) && available (p*q)))

theorem tree_ok : tree 40 1 primes=true := by decide +kernel


variable {e o m d i j t : ℕ}

private theorem hard_not_smooth {n : ℕ} (h : hard n=true) (hs : Smooth 810 n) : False := by
  simp only [hard,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1
  have hu := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hu)
  exact hp.not_dvd_one (h.2 ▸ h₁)

theorem available_of_dvd (ha : (a (2*m)).Coprime 2)
    (hd : d∣m) : available d=true := by
  unfold available
  split
  next h =>
    rw [table_eq _ (by omega) (by omega)]
    simp only [bne_iff_ne]
    exact fun hh => Nat.prime_two.not_dvd_one
      (by
        rw [←ha.gcd_eq_one]
        exact Nat.dvd_gcd ((Nat.dvd_of_mod_eq_zero hh).trans
          (term_dvd (Nat.mul_dvd_mul_left 2 hd))) dvd_rfl)
  rfl

theorem checked_false (ha : (a e).Coprime 2) (hc : (a e).Coprime (a o))
    (hs : Smooth 810 o) (h : checked e o=true) : False := by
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


theorem large_even (he : 2∣e) (hl : 5000000≤e) (ha : (a e).Coprime 2)
    (hc : (a e).Coprime (a o)) (hi : e+1=o ∨ o+1=e)
    (hs : Smooth 810 e) (ho : Smooth 810 o) :
    2^128 ≤ e ∧ ∃ p∈repeated, p^12∣e := by
  obtain ⟨m,rfl⟩ := he
  by_contra hb
  have hv {d} (hd : d∣m) := available_of_dvd ha hd
  have hf (p : ℕ) (hp : p.Prime) (hd : p∣m) : p∈primes := by
    have h := hs p hp (hd.trans (dvd_mul_left ..))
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
    exact hb ⟨by omega,p,hp,((Nat.dvd_of_mod_eq_zero h).trans hd).trans (dvd_mul_left ..)⟩
  have h := tree_sound tree_ok (one_mul m) (by omega) hstop hf (fun _ hd => hv hd)
  simp only [accepted,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h.resolve_left hl.not_gt
  apply checked_false ha hc ho
  rcases hi with hi|hi
  · rwa [←hi]
  rw [←hi] at h₂ ⊢
  simpa using h₂

end A211384Universal.EvenOdd
#print axioms A211384Universal.EvenOdd.large_even
