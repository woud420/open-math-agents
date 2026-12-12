import Mathlib

/-!
# The infinite version of the discriminant permutation problem

The finite question is https://mathoverflow.net/questions/514678 by Myungheon Lee.
The unsigned triple formulation is used in the Left to Solve reduction
mo-514678.R1. The reflection around zero is Lee's.

Here we prove a different result, the two-sided infinite version. Theorem
`connect` joins disjoint ordered pairs of distinct coprime positive integers,
avoiding the numbers already used. First make a possibly repeating walk by
subtractive Euclid. Replace successive pairs (x,y) by their multiples by cubes,
inserting k²x+ky between (x,y) and (k³x,k³y). A further jump gives space to
return to a specified unused pair. Visiting the missing values in order yields
`infinite_version`, and assigning signs and reflecting gives `integer_permutation`.
The intermediate entries can be much larger than the target values.
-/

namespace SquarePath

def Turn (x y z : ℕ) : Prop :=
  IsSquare ((y:ℤ)^2 - 4*x*z) ∨ IsSquare ((y:ℤ)^2 + 4*x*z)

theorem Turn.rev {x y z} (h : Turn x y z) : Turn z y x := by
  unfold Turn at *
  rwa [show (4:ℤ)*z*x = 4*x*z by ring]

theorem Turn.scale {x y z} (h : Turn x y z) (k : ℕ) : Turn (k*x) (k*y) (k*z) := by
  rcases h with ⟨t,ht⟩ | ⟨t,ht⟩
  · left
    refine ⟨k*t,?_⟩
    push_cast
    linear_combination (k:ℤ)^2 * ht
  · right
    refine ⟨k*t,?_⟩
    push_cast
    linear_combination (k:ℤ)^2 * ht

def Pair (x y : ℕ) := 0 < x ∧ 0 < y ∧ x ≠ y

/-- A walk allows repetitions at distance at least three. -/
inductive Walk : ℕ → ℕ → ℕ → ℕ → Prop
  | stay {x y} : Pair x y → Walk x y x y
  | step {x y z u v} : Pair x y → x ≠ z → Turn x y z → Walk y z u v → Walk x y u v

theorem Walk.trans {x y a b u v} (h : Walk x y a b) (h' : Walk a b u v) : Walk x y u v := by
  induction h with
  | stay _ => exact h'
  | step hp hn ht _ ih => exact .step hp hn ht (ih h')

theorem Walk.rev {x y u v} (h : Walk x y u v) : Walk v u y x := by
  induction h with
  | stay hp => exact .stay ⟨hp.2.1,hp.1,hp.2.2.symm⟩
  | @step x y z u v hp hn ht hw ih =>
    have hyz : Pair y z := by cases hw <;> assumption
    exact ih.trans (.step ⟨hyz.2.1,hyz.1,hyz.2.2.symm⟩ hn.symm ht.rev
      (.stay ⟨hp.2.1,hp.1,hp.2.2.symm⟩))

private theorem flip : Walk 1 2 2 1 := by
  have t₁ : Turn 1 2 3 := Or.inr ⟨4,by norm_num⟩
  have t₂ : Turn 2 3 5 := Or.inr ⟨7,by norm_num⟩
  have t₃ : Turn 3 5 22 := Or.inr ⟨17,by norm_num⟩
  have t₄ : Turn 5 22 15 := Or.inr ⟨28,by norm_num⟩
  have t₅ : Turn 22 15 2 := Or.inl ⟨7,by norm_num⟩
  have t₆ : Turn 15 2 1 := Or.inr ⟨8,by norm_num⟩
  exact .step (by unfold Pair; decide) (by decide) t₁
    (.step (by unfold Pair; decide) (by decide) t₂
    (.step (by unfold Pair; decide) (by decide) t₃
    (.step (by unfold Pair; decide) (by decide) t₄
    (.step (by unfold Pair; decide) (by decide) t₅
    (.step (by unfold Pair; decide) (by decide) t₆
    (.stay (by unfold Pair; decide)))))))

private theorem flip' : Walk 2 1 1 2 := by
  have t₁ : Turn 2 1 3 := Or.inr ⟨5,by norm_num⟩
  have t₂ : Turn 1 3 2 := Or.inl ⟨1,by norm_num⟩
  have t₃ : Turn 3 2 21 := Or.inr ⟨16,by norm_num⟩
  have t₄ : Turn 2 21 10 := Or.inl ⟨19,by norm_num⟩
  have t₅ : Turn 21 10 1 := Or.inl ⟨4,by norm_num⟩
  have t₆ : Turn 10 1 2 := Or.inr ⟨9,by norm_num⟩
  exact .step (by unfold Pair; decide) (by decide) t₁
    (.step (by unfold Pair; decide) (by decide) t₂
    (.step (by unfold Pair; decide) (by decide) t₃
    (.step (by unfold Pair; decide) (by decide) t₄
    (.step (by unfold Pair; decide) (by decide) t₅
    (.step (by unfold Pair; decide) (by decide) t₆
    (.stay (by unfold Pair; decide)))))))

private theorem reduce (x y : ℕ) (hp : Pair x y) (hc : x.Coprime y) :
    Walk x y 1 2 := by
  obtain ⟨hx,hy,hxy⟩ := hp
  by_cases h : x < y
  · by_cases hh : y = x+x
    · have he : x = 1 := hc.eq_one_of_dvd ⟨2,by omega⟩
      subst x
      subst y
      exact .stay (by unfold Pair; decide)
    have ht : Turn x y (y-x) := by
      left
      refine ⟨(y:ℤ)-2*x,?_⟩
      rw [Int.ofNat_sub h.le]
      ring
    have hu : Turn y (y-x) x := by
      right
      refine ⟨(x:ℤ)+y,?_⟩
      rw [Int.ofNat_sub h.le]
      ring
    exact .step ⟨hx,hy,hxy⟩ (by omega) ht
      (.step ⟨hy,by omega,by omega⟩ hxy.symm hu
        (reduce (y-x) x ⟨by omega,hx,by omega⟩
          ((Nat.coprime_sub_self_left h.le).mpr hc.symm)))
  · by_cases hh : x = y+y
    · have he : y = 1 := hc.symm.eq_one_of_dvd ⟨2,by omega⟩
      subst y
      subst x
      exact flip'
    have ht : Turn x y (x-y) := by
      right
      refine ⟨2*(x:ℤ)-y,?_⟩
      rw [Int.ofNat_sub (by omega : y ≤ x)]
      ring
    exact .step ⟨hx,hy,hxy⟩ (by omega) ht
      (reduce y (x-y) ⟨hy,by omega,by omega⟩
        ((Nat.coprime_sub_self_right (by omega : y ≤ x)).mpr hc.symm))
termination_by x+y
decreasing_by all_goals omega

theorem walk {x y u v : ℕ} (h : Pair x y) (hc : x.Coprime y)
    (h' : Pair u v) (hc' : u.Coprime v) : Walk x y u v :=
  (reduce x y h hc).trans (flip.trans (reduce v u ⟨h'.2.1,h'.1,h'.2.2.symm⟩ hc'.symm).rev)

/-- Finite paths are stored in reverse so a step is a cons. -/
inductive Valid : List ℕ → Prop
  | start {x y} : Pair x y → Valid [y,x]
  | more {x y z L} : Valid (y::x::L) → 0 < z → z ∉ y::x::L →
      Turn x y z → Valid (z::y::x::L)

def bridge (x y k : ℕ) := k^2*x + k*y

theorem bridge_turns (x y k : ℕ) :
    Turn x y (bridge x y k) ∧
    Turn y (bridge x y k) (k^3*x) ∧
    Turn (bridge x y k) (k^3*x) (k^3*y) := by
  refine ⟨Or.inr ⟨2*(k:ℤ)*x+y,?_⟩, Or.inl ⟨(k:ℤ)^2*x-k*y,?_⟩,
    Or.inr ⟨(k:ℤ)^3*x+2*(k:ℤ)^2*y,?_⟩⟩ <;> unfold bridge <;> push_cast <;> ring

private theorem fresh {L : List ℕ} {z : ℕ} (h : L.sum < z) : z ∉ L :=
  fun hz => h.not_ge (List.le_sum_of_mem hz)

private theorem jump {x y k : ℕ} {L : List ℕ} (h : Valid (y::x::L)) (hp : Pair x y)
    (hk : (y::x::L).sum + 2 < k) :
    Valid (k^3*y::k^3*x::bridge x y k::y::x::L) ∧
    (y::x::L).sum < bridge x y k ∧ bridge x y k < k^3 := by
  obtain ⟨hx,hy,hne⟩ := hp
  have h₁ : (y::x::L).sum < bridge x y k := by
    exact lt_of_lt_of_le (show (y::x::L).sum < k by omega)
      ((Nat.le_mul_of_pos_right _ hy).trans (Nat.le_add_left ..))
  have h₂ : bridge x y k < k^3 := by
    have hx' : x+y < k := by simp only [List.sum_cons] at hk; omega
    have hk0 : 0 < k := by omega
    have hkk : k ≤ k^2 := Nat.le_self_pow (by decide) _
    unfold bridge
    calc
      _ ≤ k^2*x + k^2*y := Nat.add_le_add_left (Nat.mul_le_mul_right _ hkk) _
      _ = k^2*(x+y) := by ring
      _ < k^2*k := Nat.mul_lt_mul_of_pos_left hx' (by positivity)
      _ = _ := by ring
  have hxk := Nat.le_mul_of_pos_right (k^3) hx
  have hyk := Nat.le_mul_of_pos_right (k^3) hy
  have hd : k^3*y ≠ k^3*x := by
    have hk0 : 0 < k := by omega
    exact fun he => hne (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k^3) he.symm)
  obtain ⟨ta,tb,tc⟩ := bridge_turns x y k
  have a := Valid.more h (by omega) (fresh h₁) ta
  have b := Valid.more a (by omega : 0 < k^3*x) (by
    rw [List.mem_cons]
    exact not_or.mpr ⟨by omega,fresh (by omega)⟩) tb
  refine ⟨.more b (by omega) ?_ tc,h₁,h₂⟩
  rw [List.mem_cons, List.mem_cons]
  exact not_or.mpr ⟨hd, not_or.mpr ⟨by omega,fresh (by omega)⟩⟩

private theorem big_jump {x y r k : ℕ} {L : List ℕ}
    (h : Valid (r^3*y::r^3*x::L)) (hr : 0 < r) (hp : Pair x y)
    (hk : (r^3*y::r^3*x::L).sum + 2 < k) :
    let w := bridge (r^3*x) (r^3*y) k
    let K := r*k
    Valid (K^3*y::K^3*x::w::r^3*y::r^3*x::L) ∧
      (r^3*y::r^3*x::L).sum < w ∧ w < K^3 := by
  have hpair : Pair (r^3*x) (r^3*y) := ⟨Nat.mul_pos (by positivity) hp.1,
    Nat.mul_pos (by positivity) hp.2.1,
    fun he => hp.2.2 (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r^3) he)⟩
  obtain ⟨ha,hb,hc⟩ := jump h hpair hk
  have hd : k ≤ r*k := Nat.le_mul_of_pos_left k hr
  refine ⟨?_,hb,hc.trans_le (Nat.pow_le_pow_left hd 3)⟩
  simpa only [mul_pow,show ∀ a, (r^3 * k^3)*a = k^3*(r^3*a) from fun a => by ring] using ha

private theorem bigger {r k u v : ℕ} (hr : u+v < r) (hk : 0 < k) (hu : 0 < u)
    (hv : 0 < v) :
    bridge v u (r*k) < bridge (r^3*u) (r^3*v) k := by
  have hr0 : 0 < r := by omega
  have hl : v < r*u := lt_of_lt_of_le (by omega : v < r) (Nat.le_mul_of_pos_right _ hu)
  have hl' : u < r^2*v := lt_of_lt_of_le (by omega : u < r)
    ((Nat.le_self_pow (by decide : 2 ≠ 0) r).trans (Nat.le_mul_of_pos_right _ hv))
  have hs := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < (r*k)^2))
    (Nat.mul_lt_mul_of_pos_left hl' (by positivity : 0 < r*k))
  unfold bridge
  exact hs.trans_eq (by ring)

private theorem return_pair {u v r : ℕ} {L : List ℕ}
    (hp : Pair u v) (hr : u+v < r) (h : Valid (r^3*v::r^3*u::L))
    (hu : u ∉ r^3*v::r^3*u::L) (hv : v ∉ r^3*v::r^3*u::L) :
    ∃ P : List ℕ, Valid (v::u::(P ++ (r^3*v::r^3*u::L))) := by
  let T := r^3*v::r^3*u::L
  let k := T.sum + 3
  let K := r*k
  let a := bridge (r^3*u) (r^3*v) k
  let b := bridge v u K
  obtain ⟨hu0,hv0,huv⟩ := hp
  have hr0 : 0 < r := by omega
  have hk : 0 < k := by unfold k; omega
  have hK : k ≤ K := Nat.le_mul_of_pos_left _ hr0
  have hsum : T.sum + 2 < k := by unfold k; omega
  obtain ⟨H,_,ha⟩ := big_jump h hr0 ⟨hu0,hv0,huv⟩ hsum
  change Valid (K^3*v::K^3*u::a::T) at H
  change a < K^3 at ha
  have hb : T.sum < b := by
    have hb' : K ≤ K*u := Nat.le_mul_of_pos_right _ hu0
    unfold b bridge
    omega
  have hba : b < a := bigger hr hk hu0 hv0
  have ht : u < T.sum := by
    have := Nat.le_mul_of_pos_left u (by positivity : 0 < r^3)
    have := Nat.mul_pos (by positivity : 0 < r^3) hv0
    simp only [T,List.sum_cons]
    omega
  have ht' : v < T.sum := by
    have := Nat.le_mul_of_pos_left v (by positivity : 0 < r^3)
    have := Nat.mul_pos (by positivity : 0 < r^3) hu0
    simp only [T,List.sum_cons]
    omega
  have ha1 := Nat.le_mul_of_pos_right (K^3) hu0
  have ha2 := Nat.le_mul_of_pos_right (K^3) hv0
  obtain ⟨ta,tb,tc⟩ := bridge_turns v u K
  have H₁ := Valid.more H (by omega : 0 < b) (by
    rw [List.mem_cons,List.mem_cons,List.mem_cons]
    exact not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,fresh hb⟩⟩⟩) tc.rev
  change u ∉ T at hu
  change v ∉ T at hv
  have H₂ := Valid.more H₁ hu0 (by simp only [List.mem_cons, hu, or_false, not_or]; repeat' first | constructor | omega) tb.rev
  have H₃ := Valid.more H₂ hv0 (by simp only [List.mem_cons, hv, or_false, not_or]; repeat' first | constructor | omega) ta.rev
  exact ⟨[b,K^3*v,K^3*u,a], H₃⟩

/-- Use a fresh scale at every step of a walk, then descend to the unscaled target. -/
theorem Walk.lift {x y u v : ℕ} (hw : Walk x y u v)
    {r : ℕ} {L : List ℕ} (hr : u+v < r) (h : Valid (r^3*y::r^3*x::L))
    (hu : u ∉ r^3*y::r^3*x::L) (hv : v ∉ r^3*y::r^3*x::L) :
    ∃ P : List ℕ, Valid (v::u::(P ++ (r^3*y::r^3*x::L))) := by
  induction hw generalizing r L with
  | stay hp => exact return_pair hp hr h hu hv
  | @step x y z u v hp hxz ht hw ih =>
    let T := r^3*y::r^3*x::L
    let k := T.sum + r + 3
    let K := r*k
    let a := bridge (r^3*x) (r^3*y) k
    have hr0 : 0 < r := by omega
    have hk : T.sum + 2 < k := by unfold k; omega
    have hk' : r < k := by unfold k; omega
    have hK : k ≤ K := Nat.le_mul_of_pos_left _ hr0
    have hK0 : 0 < K := by omega
    obtain ⟨H,ha,hb⟩ := big_jump h hr0 hp hk
    change Valid (K^3*y::K^3*x::a::T) at H
    change T.sum < a at ha
    change a < K^3 at hb
    have hz : Pair y z := by cases hw <;> assumption
    have hza := Nat.le_mul_of_pos_right (K^3) hz.2.1
    have hxa := Nat.le_mul_of_pos_right (K^3) hp.1
    have hya := Nat.le_mul_of_pos_right (K^3) hp.2.1
    have hnz : K^3*z ≠ K^3*y := fun he => hz.2.2
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < K^3) he.symm)
    have hnx : K^3*z ≠ K^3*x := fun he => hxz
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < K^3) he.symm)
    have H' := Valid.more H (by omega : 0 < K^3*z) (by
      rw [List.mem_cons,List.mem_cons,List.mem_cons]
      exact not_or.mpr ⟨hnz,not_or.mpr ⟨hnx,not_or.mpr ⟨by omega,fresh (by omega)⟩⟩⟩) (ht.scale (K^3))
    have hl : r ≤ T.sum := by
      have := (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans (Nat.le_mul_of_pos_right _ hp.1)
      simp only [T,List.sum_cons]
      omega
    change u ∉ T at hu
    change v ∉ T at hv
    obtain ⟨P,hP⟩ := ih (by omega : u+v < K) H' (by simp only [List.mem_cons, hu, or_false, not_or]; repeat' first | constructor | omega)
      (by simp only [List.mem_cons, hv, or_false, not_or]; repeat' first | constructor | omega)
    refine ⟨P ++ [K^3*z,K^3*y,K^3*x,a],?_⟩
    rw [List.append_assoc]
    exact hP

/-- Starting at a coprime pair, append fresh values and finish with any
disjoint coprime pair in the requested order. -/
theorem connect {x y u v : ℕ} {L : List ℕ}
    (h : Valid (y::x::L)) (hp : Pair x y) (hc : x.Coprime y)
    (hp' : Pair u v) (hc' : u.Coprime v)
    (hu : u ∉ y::x::L) (hv : v ∉ y::x::L) :
    ∃ P : List ℕ, Valid (v::u::(P ++ (y::x::L))) := by
  let T := y::x::L
  let r := T.sum + u + v + 3
  have hr : u + v < r := by unfold r; omega
  have hsum : T.sum + 2 < r := by unfold r; omega
  obtain ⟨H,_,hb⟩ := jump h hp hsum
  have h₁ : r ≤ bridge x y r :=
    (Nat.le_mul_of_pos_right _ hp.2.1).trans (Nat.le_add_left ..)
  have h₂ := Nat.le_mul_of_pos_right (r^3) hp.1
  have h₃ := Nat.le_mul_of_pos_right (r^3) hp.2.1
  obtain ⟨P,hP⟩ := (walk hp hc hp' hc').lift hr H
    (by rw [List.mem_cons,List.mem_cons,List.mem_cons]
        exact not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,hu⟩⟩⟩)
    (by rw [List.mem_cons,List.mem_cons,List.mem_cons]
        exact not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,hv⟩⟩⟩)
  refine ⟨P ++ [r^3*y,r^3*x,bridge x y r],?_⟩
  rw [List.append_assoc]
  exact hP

def Good (L : List ℕ) : Prop :=
  Valid L ∧ ∃ x y R, L = y::x::R ∧ Pair x y ∧ x.Coprime y

theorem extend {L : List ℕ} (h : Good L) (m : ℕ) (hm : 0 < m) :
    ∃ W : List ℕ, Good W ∧ L <:+ W ∧ L.length < W.length ∧ m ∈ W := by
  obtain ⟨ha,x,y,R,rfl,hp,hc⟩ := h
  let T := y::x::R
  let u := if m ∈ T then T.sum + 1 else m
  have hu : u ∉ T := by
    unfold u
    split
    · exact fresh (by omega)
    · assumption
  have hu0 : 0 < u := by unfold u; split <;> omega
  let v := u*(T.sum+1) + 1
  have hv : v ∉ T := fresh (by
    have := Nat.le_mul_of_pos_left (T.sum+1) hu0
    unfold v
    omega)
  have huv : u < v := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hcop : u.Coprime v := by simp [v]
  obtain ⟨P,hP⟩ := connect ha hp hc ⟨hu0,by omega,huv.ne⟩ hcop hu hv
  refine ⟨v::u::(P ++ T),⟨hP,u,v,_,rfl,⟨hu0,by omega,huv.ne⟩,hcop⟩,
    ⟨v::u::P,rfl⟩,?_,?_⟩
  · change T.length < (v::u::(P ++ T)).length
    simp only [List.length_cons,List.length_append]
    omega
  · by_cases hf : m ∈ T <;> simp [u,hf]

theorem Valid.nodup {L : List ℕ} (h : Valid L) : L.Nodup := by
  induction h with
  | start hp => simp [hp.2.2.symm]
  | more _ _ hn _ ih => exact List.nodup_cons.mpr ⟨hn,ih⟩

theorem Valid.positive {L : List ℕ} (h : Valid L) : ∀ x ∈ L, 0 < x := by
  induction h with
  | start hp => simp [hp.1,hp.2.1]
  | more _ hz _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h'
    · exact hz
    · exact ih x h'

theorem Valid.turns {L : List ℕ} (h : Valid L) (i : ℕ) (hi : i+2 < L.length) :
    Turn L[i] L[i+1] L[i+2] := by
  induction h generalizing i with
  | start hp => simp at hi
  | more h hz hn ht ih =>
    cases i with
    | zero => exact ht.rev
    | succ i =>
      exact ih i (by simp only [List.length_cons] at *; omega)

theorem Valid.forwards {L : List ℕ} (h : Valid L) (i : ℕ) (hi : i+2 < L.reverse.length) :
    Turn L.reverse[i] L.reverse[i+1] L.reverse[i+2] := by
  rw [List.getElem_reverse,List.getElem_reverse,List.getElem_reverse]
  rw [List.length_reverse] at hi
  have ht := (h.turns (L.length-1-(i+2)) (by omega)).rev
  simp only [show L.length-1-(i+2)+2 = L.length-1-i by omega,
      show L.length-1-(i+2)+1 = L.length-1-(i+1) by omega] at ht
  exact ht

noncomputable def stages : ℕ → {L : List ℕ // Good L}
  | 0 => ⟨[2,1],.start (by unfold Pair; decide),1,2,[],rfl,
      (by unfold Pair; decide),by decide⟩
  | n+1 =>
    let h := extend (stages n).property (n+1) (by omega)
    ⟨h.choose,h.choose_spec.1⟩

noncomputable def segment (n : ℕ) := (stages n).val.reverse

theorem next_segment (n : ℕ) :
    segment n <+: segment (n+1) ∧ (segment n).length < (segment (n+1)).length ∧
      n+1 ∈ segment (n+1) := by
  have hs := (extend (stages n).property (n+1) (by omega)).choose_spec.2
  unfold segment
  rw [stages]
  exact ⟨hs.1.reverse,by simp only [List.length_reverse]; exact hs.2.1,
    List.mem_reverse.mpr hs.2.2⟩

theorem nested {m n : ℕ} (hm : m ≤ n) : segment m <+: segment n := by
  induction n,hm using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ n _ ih => exact ih.trans (next_segment n).1

theorem long (i : ℕ) : i < (segment i).length := by
  induction i with
  | zero => simp [segment,stages]
  | succ n ih => exact Nat.succ_lt_succ ih |>.trans_le (next_segment n).2.1

noncomputable def entry (i : ℕ) := (segment i)[i]'(long i)

theorem stable {i n : ℕ} (hi : i < (segment n).length) : entry i = (segment n)[i] := by
  rcases le_total i n with h|h
  · exact (nested h).getElem (long i)
  · exact ((nested h).getElem hi).symm

theorem permutation : Set.BijOn entry Set.univ (Set.Ioi 0) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    exact (stages i).property.1.positive _ (List.mem_reverse.mp (List.getElem_mem (long i)))
  · intro i _ j _ he
    let n := i+j
    have hn := long n
    rw [stable (n:=n) (i:=i) (by unfold n at *; omega),
        stable (n:=n) (i:=j) (by unfold n at *; omega)] at he
    have hd : (segment n).Nodup := by
      simpa [segment] using (stages n).property.1.nodup
    exact hd.getElem_inj_iff.mp he
  · intro m hm
    change 0 < m at hm
    cases m with
    | zero => omega
    | succ n =>
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (next_segment n).2.2
      exact ⟨i,Set.mem_univ _,(stable hi).trans he⟩

theorem all_turns (i : ℕ) : Turn (entry i) (entry (i+1)) (entry (i+2)) := by
  have hi := long (i+2)
  rw [stable (i:=i) (n:=i+2) (by omega),stable (i:=i+1) (n:=i+2) (by omega),stable hi]
  exact (stages (i+2)).property.1.forwards _ hi

theorem infinite_version :
    ∃ b : ℕ → ℕ, Set.BijOn b Set.univ (Set.Ioi 0) ∧
      ∀ i, IsSquare ((b (i+1):ℤ)^2 - 4*b i*b (i+2)) ∨
        IsSquare ((b (i+1):ℤ)^2 + 4*b i*b (i+2)) :=
  ⟨entry,permutation,all_turns⟩

open Classical in
noncomputable def signed : ℕ → ℤ
  | 0 => entry 0
  | 1 => entry 1
  | i+2 =>
    if IsSquare ((entry (i+1):ℤ)^2 - 4*signed i*entry (i+2)) then entry (i+2)
    else -(entry (i+2):ℤ)

theorem signs (i : ℕ) : signed i = entry i ∨ signed i = -(entry i:ℤ) := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inl rfl
  | i+2 => rw [signed]; split <;> simp

theorem signed_sq (i : ℕ) : signed i ^ 2 = (entry i : ℤ)^2 := by
  rcases signs i with h|h <;> simp [h]

theorem signed_turn (i : ℕ) :
    IsSquare (signed (i+1)^2 - 4*signed i*signed (i+2)) := by
  rw [signed_sq, signed]
  split
  · assumption
  · rename_i hn
    rcases signs i with h|h <;> rw [h] at hn ⊢ <;> simp only [mul_neg, neg_mul, neg_neg,
      sub_neg_eq_add] at hn ⊢
    · exact Or.resolve_left (all_turns i) hn
    · exact Or.resolve_right (all_turns i) hn

theorem abs_signed (i : ℕ) : |signed i| = (entry i : ℤ) := by
  rcases signs i with h|h <;> simp [h]

theorem signed_ne (i : ℕ) : signed i ≠ 0 := by
  have hp : 0 < entry i := permutation.mapsTo (Set.mem_univ i)
  intro he
  have := abs_signed i
  rw [he,abs_zero] at this
  omega

theorem abs_inj {i j : ℕ} (h : |signed i| = |signed j|) : i = j := by
  rw [abs_signed,abs_signed] at h
  exact permutation.injOn (Set.mem_univ i) (Set.mem_univ j) (by exact_mod_cast h)

/-- Reflect around zero and negate on the negative side. -/
noncomputable def zig (i : ℤ) : ℤ :=
  if i = 0 then 0 else if 0 < i then signed (i.toNat-1) else -signed ((-i).toNat-1)

theorem zig_pos (i : ℕ) : zig (i+1) = signed i := by
  simp [zig,show (i:ℤ)+1 ≠ 0 by omega,show (0:ℤ) < i+1 by omega]

theorem zig_zero : zig 0 = 0 := by simp [zig]

theorem zig_odd (i : ℤ) : zig (-i) = -zig i := by
  unfold zig
  split_ifs <;> simp_all <;> omega

private theorem cases_int (i : ℤ) :
    i = 0 ∨ (∃ t : ℕ, i = t+1) ∨ (∃ t : ℕ, i = -(t+1:ℤ)) := by
  rcases lt_trichotomy i 0 with h|h|h
  · exact Or.inr (Or.inr ⟨(-i).toNat-1,by omega⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i.toNat-1,by omega⟩)

theorem zig_bij : Function.Bijective zig := by
  have hs {i j : ℕ} (h : signed i = -signed j) : False := by
    have hij : i = j := abs_inj (by rw [h,abs_neg])
    subst j
    exact signed_ne i (by omega)
  constructor
  · intro x y h
    rcases cases_int x with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases cases_int y with rfl|⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [zig_zero,zig_odd,zig_pos,neg_inj] at h
    · rfl
    · exact (signed_ne _ h.symm).elim
    · exact (signed_ne _ (neg_eq_zero.mp h.symm)).elim
    · exact (signed_ne _ h).elim
    · have := abs_inj (congrArg abs h)
      omega
    · exact (hs h).elim
    · exact (signed_ne _ (neg_eq_zero.mp h)).elim
    · exact (hs h.symm).elim
    · have := abs_inj (congrArg abs h)
      omega
  · intro z
    by_cases hz : z = 0
    · exact ⟨0,zig_zero.trans hz.symm⟩
    obtain ⟨i,_,hi⟩ := permutation.surjOn (show z.natAbs ∈ Set.Ioi (0:ℕ) from
      Int.natAbs_pos.mpr hz)
    have ha : |signed i| = |z| := by rw [abs_signed,hi]; simp
    rcases abs_eq_abs.mp ha with he|he
    · exact ⟨i+1,(zig_pos i).trans he⟩
    · exact ⟨-(i+1:ℤ),by rw [zig_odd,zig_pos,he,neg_neg]⟩

theorem zig_turn (i : ℤ) :
    IsSquare (zig i ^ 2 - 4 * zig (i-1) * zig (i+1)) := by
  have hpos (j : ℤ) (hj : 0 < j) :
      IsSquare (zig j ^ 2 - 4 * zig (j-1) * zig (j+1)) := by
    by_cases he : j = 1
    · subst j
      rw [sub_self,zig_zero,mul_zero,zero_mul,sub_zero]
      exact IsSquare.sq _
    obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k + 2 := ⟨j.toNat-2,by omega⟩
    rw [show j-1 = k+1 by omega,show j+1 = ((k+2:ℕ):ℤ)+1 by omega,
        show j = ((k+1:ℕ):ℤ)+1 by omega, zig_pos,zig_pos,zig_pos]
    exact signed_turn k
  rcases lt_trichotomy i 0 with h|h|h
  · have ht := hpos (-i) (by omega)
    rw [show -i-1 = -(i+1) by ring,show -i+1 = -(i-1) by ring,
        zig_odd,zig_odd,zig_odd] at ht
    convert ht using 1
    ring
  · subst i
    refine ⟨2*zig 1,?_⟩
    rw [zero_sub,zero_add,zig_odd,zig_zero]
    ring
  · exact hpos _ h

theorem integer_permutation :
    ∃ a : ℤ → ℤ, Function.Bijective a ∧
      ∀ i, IsSquare (a i ^ 2 - 4 * a (i-1) * a (i+1)) :=
  ⟨zig,zig_bij,zig_turn⟩

end SquarePath
