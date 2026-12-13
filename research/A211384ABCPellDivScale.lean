import A211384ABCPellDivSizes

/-!
# Comparing the conic parameter and the height

Clearing u from the quadratic equation gives a second expression
for the resultant. Its nonvanishing bounds v by a multiple of g.
The reverse bound follows from the linear equation.
-/

namespace A211384ABC.DivGap

set_option maxHeartbeats 2000000

variable {K H X Y t s R D k u v g : ℕ} {j : ℤ}

private theorem slope {a b m n U V g Q Z : ℤ}
    (hk : 100≤K) (hg : 0<g.natAbs) (hv : 0<V.natAbs) (hu : U.natAbs≤K*V.natAbs)
    (ha : a.natAbs≤K^3) (hb : b.natAbs≤K^3) (hm : m.natAbs≤K^3) (hn : n.natAbs≤K^3)
    (hQ : 0<Q.natAbs) (hQ' : Q.natAbs≤K^10) (hZ : 0<Z.natAbs)
    (he : g*Q= -m*U-n*V)
    (hz : V^2*Z=Q*(m^2-g*(a*(n*V-m*U)-b*m*V))) :
    g.natAbs≤K^5*V.natAbs ∧ V.natAbs≤K^18*g.natAbs := by
  have h₀ : V.natAbs≤K*V.natAbs := by simpa using Nat.mul_le_mul_right V.natAbs (show 1≤K by omega)
  constructor
  · calc
      _ ≤ (g*Q).natAbs := by rw [Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ hQ
      _ ≤ (-m*U).natAbs+(n*V).natAbs := by rw [he];exact Int.natAbs_sub_le ..
      _ ≤ K^3*(K*V.natAbs)+K^3*(K*V.natAbs) := by
        simp only [Int.natAbs_mul,Int.natAbs_neg]
        exact Nat.add_le_add (Nat.mul_le_mul hm hu) (Nat.mul_le_mul hn h₀)
      _ = 2*K^4*V.natAbs := by ring
      _ ≤ _ := by rw [pow_succ' K 4];gcongr;omega
  have h₁ : (a*(n*V-m*U)-b*m*V).natAbs≤3*K^7*V.natAbs := by
    apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul (b*m),Int.natAbs_mul b]
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)) _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul m]
    calc
      _ ≤ K^3*(K^3*(K*V.natAbs)+K^3*(K*V.natAbs))+K^3*K^3*(K*V.natAbs) := by
        exact Nat.add_le_add (Nat.mul_le_mul ha (Nat.add_le_add (Nat.mul_le_mul hn h₀)
          (Nat.mul_le_mul hm hu))) (Nat.mul_le_mul (Nat.mul_le_mul hb hm) h₀)
      _ = _ := by ring
  have h₂ : (m^2).natAbs≤g.natAbs*(K^7*V.natAbs) := by
    rw [Int.natAbs_pow]
    calc
      _ ≤ (K^3)^2 := Nat.pow_le_pow_left hm 2
      _ = K^6 := by ring
      _ ≤ K^7 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ K^7*V.natAbs := Nat.le_mul_of_pos_right _ hv
      _ ≤ _ := Nat.le_mul_of_pos_left _ hg
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    _ ≤ (V^2*Z).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_pow,←sq];exact Nat.le_mul_of_pos_right _ hZ
    _ ≤ K^10*((m^2).natAbs+g.natAbs*(a*(n*V-m*U)-b*m*V).natAbs) := by
      rw [hz,Int.natAbs_mul,←Int.natAbs_mul g]
      exact Nat.mul_le_mul hQ' (Int.natAbs_sub_le ..)
    _ ≤ K^10*(g.natAbs*(K^7*V.natAbs)+g.natAbs*(3*K^7*V.natAbs)) := by gcongr
    _ = 4*K^17*g.natAbs*V.natAbs := by ring
    _ ≤ _ := by rw [pow_succ' K 17];gcongr;omega

theorem coordinates {U G : ℤ} {b : ℕ} (hG : G.natAbs=g) (hU : U.natAbs=u) (hk : 100≤K)
    (hd : D≤K) (hs : s≤K) (hr : R≤K) (hj : j.natAbs≤K) (hb : 0<b) (hb' : b≤K)
    (hh : 2≤H) (ht : 2*t≤K*H) (hu : t=g*u) (hv : H≤g*v+1)
    (he : G*quad D s R j U v=b*lin D R j U v)
    (hco : IsCoprime U (v:ℤ)) (hZ : res D s R j≠0) :
    g≤K^10*v ∧ v≤K^36*g ∧ u≤K*v ∧
    0<(quad D s R j U v).natAbs ∧ (quad D s R j U v).natAbs≤K^12 := by
  have hg₀ : 0<g*v := by omega
  have hg := Nat.pos_of_mul_pos_right hg₀
  have hv₀ := Nat.pos_of_mul_pos_left hg₀
  have hu₀ : u≤K*v := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [←hu,mul_left_comm]
    apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
    rw [mul_left_comm 2]
    exact ht.trans (Nat.mul_le_mul_left _ (by omega))
  have hd₁ : (D:ℤ).natAbs≤K := hd
  have hs₁ : (s:ℤ).natAbs≤K := hs
  have hr₁ : (R:ℤ).natAbs≤K := hr
  let Z := (b:ℤ)^2*res D s R j
  have hz : Z≠0 := mul_ne_zero (by positivity) hZ
  have hz' : Z.natAbs≤K^12 := by
    rw [show Z=(b:ℤ)^2*res D s R j by rfl,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    rw [show K^12=K^2*K^10 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb' _) (small_res hk hd₁ hs₁ hr₁ hj)
  have h₁ : G*quad D s R j U v= -((b:ℤ)*(2*D*R))*U-(b*(D*R+2*j))*v := by
    rw [he];unfold lin;ring
  have h₀ : quad D s R j U v ∣ Z := by
    have h := scaled_res (a:=2*D*s) (b:= -2*D*(s+R)) (c:= -j) (by unfold quad;ring) h₁ hco
    convert h using 1
    unfold Z res;ring
  have hQ := Int.natAbs_pos.mpr (ne_zero_of_dvd_ne_zero hz h₀)
  have hQ' := (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr h₀)).trans hz'
  obtain ⟨ha,hb₁,_,hm,hn⟩ := small_coeff hk hd₁ hs₁ hr₁ hj
  have hk' : K≤K^2 := Nat.le_self_pow (by decide) _
  have hk₁ : K^3≤(K^2)^3 := Nat.pow_le_pow_left hk' _
  have hk₂ : K*K^3≤(K^2)^3 := by
    rw [←pow_succ',←pow_mul];exact Nat.pow_le_pow_right (by omega) (by decide)
  have hk₃ : K^12≤(K^2)^10 := by
    rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ := slope (g:=G) (V:=v) (U:=U) (hk.trans hk') (by omega) hv₀
    (by rw [hU];exact hu₀.trans (Nat.mul_le_mul_right _ hk'))
    (ha.trans hk₁) (hb₁.trans hk₁)
    (by rw [Int.natAbs_mul,Int.natAbs_natCast];exact (Nat.mul_le_mul hb' hm).trans hk₂)
    (by rw [Int.natAbs_mul,Int.natAbs_natCast];exact (Nat.mul_le_mul hb' hn).trans hk₂)
    hQ (hQ'.trans hk₃) (Int.natAbs_pos.mpr hz) h₁ (by
      rw [mul_sub _ (_^2:ℤ),←mul_assoc (quad ..),mul_comm (quad ..) G,he]
      unfold Z quad res lin;ring)
  rw [hG,Int.natAbs_natCast,←pow_mul,←pow_mul] at h₂
  exact ⟨h₂.1,h₂.2,hu₀,hQ,hQ'⟩

private theorem xbound {T W Y : ℤ}
    (hh : 2≤H) (hx : X≤Y.natAbs+1)
    {b : ℕ} (hb : 0<b) (hb' : b≤K) (hs : s≤K) (hr : 0<R) (hr' : R≤K) (ht : 1≤t)
    (hT : T.natAbs=t) (hW : W.natAbs=H)
    (her : b*(b*Y+T)*R+s*b*T*(W+1)=s*W*T^2) : X≤5*K^2*H*t^2 := by
  have h₀ : (b:ℤ)^2*Y*R=s*W*T^2-s*b*T*(W+1)-b*T*R := by
    linear_combination her
  have h₁ : t≤t^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (Y.natAbs+1)*R := hx.trans (Nat.le_mul_of_pos_right _ hr)
    _ ≤ ((b:ℤ)^2*Y*R).natAbs+R := by
      rw [add_mul,one_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
        Int.natAbs_natCast]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))) _
    _ ≤ (s*W*T^2).natAbs+(s*b*T*(W+1)).natAbs+(b*T*R).natAbs+R := by
      rw [h₀]
      exact Nat.add_le_add_right ((Int.natAbs_sub_le ..).trans (Nat.add_le_add_right
        (Int.natAbs_sub_le ..) _)) _
    _ ≤ K^2*H*t^2+K^2*t^2*(2*H)+(t^2*(K^2*H))+(t^2*(K^2*H)) := by
      simp only [Int.natAbs_mul,Int.natAbs_pow,hT,hW,Int.natAbs_natCast]
      have h₂ : (W+1).natAbs≤2*H := by omega
      have h₃ := hr'.trans (Nat.le_mul_of_pos_right _ (show 0<H by omega))
      have h₄ : K≤K^2 := Nat.le_self_pow (by decide) _
      have h₅ : s*b≤K^2 := by rw [sq];gcongr
      have h₆ : b*t*R≤t^2*(K^2*H) := calc
        _ ≤ K*t^2*(K*H) := by gcongr
        _ = _ := by ring
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hs.trans h₄))) (by gcongr)) h₆)
        ((h₃.trans (Nat.mul_le_mul_right _ h₄)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    _ = _ := by ring

theorem heights {U T W Y : ℤ} (hU : U.natAbs=u) (hT : T.natAbs=t)
    (hW : W.natAbs=H) (hk : 100≤K) (hh : K^40≤H)
    (hx : X≤Y.natAbs+1) (hx' : H^3≤K*X)
    {b : ℕ} (hb : 0<b) (hb' : b≤K) (hs : s≤K) (hr : 0<R) (hr' : R≤K) (ht : 1≤t)
    (her : b*(b*Y+T)*R+s*b*T*(W+1)=s*W*T^2)
    (hu : t=g*u) (hv : H≤g*v+1) (hv₁ : g*v≤2*K*H)
    (hg' : g≤K^10*v) (hv' : v≤K^36*g) (hu' : u≤K*v)
    {Q f : ℤ} (hQ : 0<Q.natAbs) (hf : f=Q*(W*U-v)) :
    0<u+v ∧ (u+v)^2≤K^40*H ∧ H≤K^40*(u^2+v^2) ∧ H^3≤K^40*f.natAbs^2 := by
  have hh₀ : 2≤H := le_trans (by omega : 2≤K)
    ((Nat.le_self_pow (by decide) _).trans hh)
  have hg₀ : 0<g*v := by omega
  have hg := Nat.pos_of_mul_pos_right hg₀
  have hv₀ := Nat.pos_of_mul_pos_left hg₀
  have h₀ : g^2≤2*K^11*H := calc
    _ ≤ K^10*v*g := by rw [sq];exact Nat.mul_le_mul_right _ hg'
    _ = K^10*(g*v) := by ring
    _ ≤ K^10*(2*K*H) := Nat.mul_le_mul_left _ hv₁
    _ = _ := by ring
  have h₁ : v^2≤2*K^37*H := calc
    _ ≤ K^36*g*v := by rw [sq];exact Nat.mul_le_mul_right _ hv'
    _ = K^36*(g*v) := by ring
    _ ≤ K^36*(2*K*H) := Nat.mul_le_mul_left _ hv₁
    _ = _ := by ring
  have h₂ : H≤10*K^14*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H^2 by positivity)
    calc
      _ = H^3 := by ring
      _ ≤ K*X := hx'
      _ ≤ K*(5*K^2*H*t^2) := Nat.mul_le_mul_left _ (xbound hh₀ hx hb hb' hs hr hr' ht hT hW her)
      _ ≤ K*(5*K^2*H*((2*K^11*H)*u^2)) := by rw [hu,mul_pow];gcongr
      _ = _ := by ring
  have h₃ : H*u≤4*f.natAbs := by
    have hu₂ : 4*K≤u := by
      by_contra! h
      have h₄ : H≤160*K^16 := calc
        _ ≤ 10*K^14*(4*K)^2 := h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))
        _ = _ := by ring
      have h₅ := (Nat.pow_le_pow_right (show 0<K by omega) (by decide : 18≤40)).trans hh
      rw [show K^18=K^2*K^16 by ring] at h₅
      have h₆ := Nat.le_of_mul_le_mul_right (h₅.trans h₄) (show 0<K^16 by positivity)
      nlinarith only [h₆,hk]
    have h₄ : 4*v≤3*H*u := by
      have : v≤g*v := Nat.le_mul_of_pos_left _ hg
      linarith only [this,hv₁,Nat.mul_le_mul_right H hu₂,show 0≤K*H by positivity]
    have h₅ := Int.natAbs_add_le (W*U-v) v
    rw [sub_add_cancel,Int.natAbs_mul,hU,hW,Int.natAbs_natCast] at h₅
    rw [hf,Int.natAbs_mul]
    apply le_trans (b:=4*(W*U-v).natAbs)
    · linarith only [h₄,h₅]
    exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hQ)
  refine ⟨by omega,?_,?_,?_⟩
  · calc
      _ ≤ (2*K*v)^2 := by
        apply Nat.pow_le_pow_left
        have : v≤K*v := Nat.le_mul_of_pos_left _ (by omega)
        nlinarith
      _ = 4*K^2*v^2 := by ring
      _ ≤ 4*K^2*(2*K^37*H) := by gcongr
      _ = 8*K^39*H := by ring
      _ ≤ K*K^39*H := by
        gcongr;omega
      _ = _ := by ring
  · calc
      _ ≤ 2*(g*v) := by omega
      _ ≤ 2*(K^10*v*v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg')
      _ = (2*K^10)*v^2 := by ring
      _ ≤ (K*K^10)*(u^2+v^2) := by gcongr <;> omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [←pow_succ'];exact Nat.pow_le_pow_right (by omega) (by decide))
  · calc
      _ = H*H^2 := by ring
      _ ≤ 10*K^14*u^2*H^2 := Nat.mul_le_mul_right _ h₂
      _ = 10*K^14*(H*u)^2 := by ring
      _ ≤ 10*K^14*(4*f.natAbs)^2 := by gcongr
      _ = 160*K^14*f.natAbs^2 := by ring
      _ ≤ K^26*K^14*f.natAbs^2 := by
        have : K^2≤K^26 := Nat.pow_le_pow_right (by omega) (by decide)
        gcongr;nlinarith
      _ = _ := by ring

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.coordinates
#print axioms A211384ABC.DivGap.heights
