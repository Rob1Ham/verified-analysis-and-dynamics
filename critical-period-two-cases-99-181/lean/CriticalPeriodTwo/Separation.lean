import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
open Real
namespace JournalSeparation

def K (b : ℝ) := 2*max 1 (max (b+1) (1/b))
def V (b : ℝ) := K b^2
def T (b : ℝ) := V b / ((b+1)*V b-1)
def rho (b : ℝ) := (K b)^30

theorem basic {b : ℝ} (hb : 0<b) :
    2≤K b ∧ b+1≤K b/2 ∧ 1/b≤K b/2 ∧ 1≤V b ∧
    0<T b ∧ T b≤1 ∧ T b<V b ∧ (b+1)*V b*T b=V b+T b := by
  have hk : 2≤K b := by unfold K; linarith [le_max_left (1:ℝ) (max (b+1) (1/b))]
  have hbK : b+1≤K b/2 := by unfold K; linarith [(le_max_left (b+1) (1/b)).trans (le_max_right 1 _)]
  have hbi : 1/b≤K b/2 := by unfold K; linarith [(le_max_right (b+1) (1/b)).trans (le_max_right 1 _)]
  have hv : K b≤V b := by unfold V; nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0≤K b by linarith)]
  have hV : 1≤V b := by linarith
  have hprod : 2≤(K b)*b := by linarith [(div_le_iff₀ hb).1 hbi]
  have hVB : 2≤b*V b := by nlinarith [mul_le_mul_of_nonneg_left hv hb.le]
  have hden : 1<(b+1)*V b-1 := by nlinarith
  refine ⟨hk,hbK,hbi,hV,div_pos (by linarith) (by linarith),?_,?_,?_⟩
  · apply (div_le_one (by linarith : 0<(b+1)*V b-1)).2; nlinarith
  · apply (div_lt_iff₀ (by linarith : 0<(b+1)*V b-1)).2
    nlinarith [mul_lt_mul_of_pos_left hden (show 0<V b by linarith)]
  · unfold T; field_simp; ring

def nextH (b l H z : ℝ) := (H+l)/(b*z+l)
def nextL (b H z h : ℝ) := (z+H)/(b*h+H)

/-- Two small consecutive low-parity entries and the intervening high
entry advance to the next such triple. -/
theorem invariant {b l H z : ℝ} (hb : 0<b) (hl : 0<l) (hz : 0<z)
    (hlT : l≤T b) (hzT : z≤T b) (hH : V b≤H) :
    V b ≤ nextH b l H z ∧ nextL b H z (nextH b l H z)≤T b := by
  obtain ⟨hk,hbK,_,hv,hT,hT1,hTV,he⟩ := basic hb
  have hHv : 0<H := by linarith
  have hd : 0<b*z+l := by positivity
  let D := (b+1)*T b
  have hD : 0<D := by dsimp [D]; positivity
  have bh : b*T b≤H := by
    have hvk : K b≤V b := by unfold V; nlinarith [mul_nonneg (show 0≤K b by linarith) (show 0≤K b-1 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hT1 hb.le]
  have hstep : (H+T b)/D ≤ nextH b l H z := by
    apply (div_le_div_iff₀ hD hd).2
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr hlT),
      mul_nonneg (sub_nonneg.mpr hzT) (mul_nonneg hb.le (show 0≤H+T b by linarith))]
  have hnew : V b≤nextH b l H z := by
    apply le_trans _ hstep; apply (le_div_iff₀ hD).2
    dsimp [D]; nlinarith
  have hd2 : 0<b*nextH b l H z+H := by nlinarith [mul_nonneg hb.le (show 0≤nextH b l H z by linarith)]
  refine ⟨hnew,(div_le_iff₀ hd2).2 ?_⟩
  have hstep' := (div_le_iff₀ hD).1 hstep
  have hdgt : 1 < D := by
    by_contra! hle
    have hmul := mul_le_mul_of_nonneg_right hle (show 0≤V b by linarith)
    dsimp [D] at hmul; nlinarith only [he,hmul,hT]
  have hV := mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hdgt.le)
  dsimp [D] at hstep' hV
  have hh := mul_le_mul_of_nonneg_left hstep' hb.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hzT) (show 0≤b+1 by linarith)]

/-- While the high parity exceeds K^5 the maximum of the two low
entries loses at least K^(-6) every two returns until it reaches T. -/
theorem descent {b l H z u : ℝ} (hb : 0<b) (hl : 0<l) (hz : 0<z)
    (hW : K b^5≤H) (hlU : l≤u) (hzU : z≤u) (hu : T b≤u) (hu1 : u≤1) :
    H/(K b) ≤ nextH b l H z ∧ nextL b H z (nextH b l H z) ≤ u-1/(K b)^6 := by
  obtain ⟨hk,hbK,_,hv,hT,hT1,hTV,hrel⟩ := basic hb
  let k := K b
  have hk2 : 2≤k := hk
  have hk0 : 0<k := by linarith
  have hu0 : 0<u := lt_of_lt_of_le hT hu
  have hh : 0<H := lt_of_lt_of_le (pow_pos hk0 _) hW
  let D := (b+1)*u
  have hd : 0<D := by dsimp [D]; positivity
  have hdK : D≤k := by dsimp [D,k]; nlinarith [mul_le_mul_of_nonneg_left hu1 (show 0≤b+1 by linarith)]
  have hdK' : D+b≤k := by dsimp [D,k]; nlinarith [mul_le_mul_of_nonneg_left hu1 (show 0≤b+1 by linarith)]
  have hd0 : 0<b*z+l := by positivity
  have hcond : b*z+l≤D := by dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left hzU hb.le]
  have upperD : H/D≤nextH b l H z := by
    apply (div_le_div_iff₀ hd hd0).2
    nlinarith [mul_le_mul_of_nonneg_left hcond hh.le,mul_pos hl hd]
  have hpH : 0<nextH b l H z := div_pos (by linarith) hd0
  have hstep : H/k≤nextH b l H z := le_trans (div_le_div_of_nonneg_left hh.le hd hdK) upperD
  refine ⟨hstep,?_⟩
  have hk3 : 1≤k^3 := one_le_pow₀ (by linarith)
  have hk3pos : 0<k^3 := by positivity
  have hTlow : 1/k≤T b := by
    apply (div_le_iff₀ hk0).2
    have hprod : 1≤(b+1)*T b := by
      by_contra! hn
      have hzv := mul_lt_mul_of_pos_left hn (show 0<V b by linarith)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show b+1≤k by dsimp [k];linarith) hT.le]
  have huK : 1≤u*k := (div_le_iff₀ hk0).1 (hTlow.trans hu)
  have hDgap : 1/k^3 ≤ D-1 := by
    apply (div_le_iff₀ hk3pos).2
    have hA : 0≤(b+1)*(u-T b) := by positivity
    have hfrac : V b*((b+1)*T b-1)=T b := by linear_combination hrel
    have hSmall := (div_le_iff₀ hk0).1 hTlow
    have hcomp := mul_le_mul_of_nonneg_left hA (pow_nonneg hk0.le 3)
    change 1≤((b+1)*u-1)*k^3
    change k^2*((b+1)*T b-1)=T b at hfrac
    nlinarith [congrArg (fun r : ℝ => r*k) hfrac]
  have small : D/H≤1/k^4 := by
    apply (div_le_div_iff₀ hh (pow_pos hk0 _)).2
    change k^5≤H at hW
    nlinarith [mul_le_mul_of_nonneg_right hdK (pow_nonneg hk0.le 4)]
  have half : 2/k^4 ≤ 1/k^3 := by
    apply (div_le_div_iff₀ (pow_pos hk0 _) (pow_pos hk0 _)).2
    nlinarith [mul_le_mul_of_nonneg_right hk2 (pow_nonneg hk0.le 3)]
  have diff : 1/(2*k^3) ≤ D-1-D/H := by
    have hid : 2*(1/(2*k^3))=1/k^3 := by field_simp
    linarith only [small,half,hDgap,hid,show 2/k^4=2*(1/k^4) by ring]
  have hdrop : 1/k^6 ≤ u*(D-1-D/H)/(D+b) := by
    have hk6 : 0<k^6 := by positivity
    apply (le_div_iff₀ (by positivity : 0<D+b)).2
    have hdif := mul_le_mul_of_nonneg_left diff hu0.le
    have hfact : (1/k^6)*k ≤ (1/k)*(1/(2*k^3)) := by
      field_simp; nlinarith [mul_nonneg (show 0≤k-2 by linarith) (pow_nonneg hk0.le 4)]
    exact le_trans (mul_le_mul_of_nonneg_left hdK' (by positivity)) (hfact.trans
      ((mul_le_mul_of_nonneg_right (hTlow.trans hu) (by positivity)).trans hdif))
  have hlower := (div_le_iff₀ hd).1 upperD
  have hLbound : nextL b H z (nextH b l H z) ≤ (1+u/H)*D/(D+b) := by
    have hs : 0<b*(H/D)+H := by positivity
    calc
      _ ≤ (u+H)/(b*(H/D)+H) := by
        apply div_le_div₀ (by positivity) (by linarith only [hzU]) hs
        exact add_le_add (mul_le_mul_of_nonneg_left upperD hb.le) le_rfl
      _ = _ := by field_simp [hh.ne',hd.ne',hs.ne',(show D+b≠0 by positivity)]; ring
  apply hLbound.trans
  have heq : (1+u/H)*D/(D+b) + u*(D-1-D/H)/(D+b)=u := by
    dsimp [D]; field_simp; ring
  linarith only [heq,hdrop]

/-- Each pair of two-step returns reduces the upper bound on both low
terms. The finite budget for the high parity is explicit. -/
theorem finite_entry {b : ℝ} (hb : 0<b) (N : ℕ) (hN : (K b)^6 ≤ N)
    {l H : ℕ → ℝ} (hl : ∀ n, 0<l n)
    (recH : ∀ n,H (n+1)=nextH b (l n) (H n) (l (n+1)))
    (recL : ∀ n,l (n+2)=nextL b (H n) (l (n+1)) (H (n+1)))
    (h0 : l 0≤1) (h1 : l 1≤1) (large : (K b)^(2*N+6)≤H 0) :
    ∀ j : ℕ, l (2*N+j)≤T b ∧ V b≤H (2*N+j) := by
  obtain ⟨hk,_,_,_,hT,hT1,_,_⟩ := basic hb
  let k := K b
  have hk1 : 1≤k := by dsimp [k];linarith
  have hk0 : 0<k := by linarith
  let cap := fun j : ℕ => max (T b) (1-(j:ℝ)/k^6)
  have upper (j : ℕ) : cap j≤1 := by
    apply max_le hT1; linarith [div_nonneg (Nat.cast_nonneg j) (pow_nonneg hk0.le 6)]
  have dec (j : ℕ) : cap j-1/k^6≤cap (j+1) := by
    have adj : 1-(j:ℝ)/k^6-1/k^6=1-((j+1:ℕ):ℝ)/k^6 := by push_cast; ring
    rcases le_total (1-(j:ℝ)/k^6) (T b) with hh|hh
    · rw [show cap j=T b from max_eq_left hh]
      exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
    · rw [show cap j=1-(j:ℝ)/k^6 from max_eq_right hh,adj]
      exact le_max_right _ _
  have bounds (j : ℕ) (hj : j≤N) :
      l (2*j)≤cap j ∧ l (2*j+1)≤cap j ∧ k^(2*(N-j)+6)≤H (2*j) := by
    induction j with
    | zero => simpa [cap,hT1,k] using And.intro h0 (And.intro h1 large)
    | succ j ih =>
      have hj' : j<N := by omega
      obtain ⟨ha,hb',hh⟩ := ih (by omega)
      let m := 2*(N-(j+1))+6
      have hm : 6≤m := by dsimp [m];omega
      rw [show 2*(N-j)+6=m+1+1 by dsimp [m];omega] at hh
      have budget {i r : ℕ} (hh : k^(r+1)≤H i) (hlow : H i/k≤H (i+1)) :
          k^r≤H (i+1) := by
        apply le_trans _ hlow
        exact (le_div_iff₀ hk0).2 (by simpa only [pow_succ] using hh)
      have reduce (i : ℕ) (hW : k^5≤H i) (h1 : l i≤cap j) (h2 : l (i+1)≤cap j) :
          H i/k≤H (i+1) ∧ l (i+2)≤cap (j+1) ∧ l (i+2)≤cap j := by
        have h := descent hb (hl i) (hl (i+1)) hW h1 h2 (le_max_left _ _) (upper j)
        rw [← recH,←recL] at h
        exact ⟨h.1,h.2.trans (dec j),h.2.trans (sub_le_self _ (by positivity))⟩
      have hW := (pow_le_pow_right₀ hk1 (show 5≤m+1+1 by omega)).trans hh
      obtain ⟨hfirst,b1,c1⟩ := reduce (2*j) hW ha hb'
      have hb1 := budget hh hfirst
      have hW' := (pow_le_pow_right₀ hk1 (show 5≤m+1 by omega)).trans hb1
      obtain ⟨hsecond,b2,_⟩ := reduce (2*j+1) hW' hb' c1
      exact ⟨by simpa [Nat.mul_succ] using b1,by simpa [Nat.mul_succ,Nat.add_assoc] using b2,
        by simpa [Nat.mul_succ,m] using budget hb1 hsecond⟩
  obtain ⟨hl0,hl1,hHigh⟩ := bounds N le_rfl
  have hcap : cap N=T b := by
    apply max_eq_left
    have := (one_le_div (pow_pos hk0 6)).2 hN
    linarith
  rw [hcap] at hl0 hl1
  simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add] at hHigh
  have hV : V b≤H (2*N) := (pow_le_pow_right₀ hk1 (by decide : 2≤6)).trans hHigh
  have stable (j : ℕ) : l (2*N+j)≤T b ∧ l (2*N+j+1)≤T b ∧ V b≤H (2*N+j) := by
    induction j with
    | zero => simpa using And.intro hl0 (And.intro hl1 hV)
    | succ j ih =>
      obtain ⟨hA,hB,hC⟩ := ih
      have hn := invariant hb (hl (2*N+j)) (hl (2*N+j+1)) hA hB hC
      rw [←recH,←recL] at hn
      exact ⟨hB,hn.2,hn.1⟩
  exact fun j => ⟨(stable j).1,(stable j).2.2⟩

theorem journal_threshold {b m M : ℝ} (hb : 0<b) (hM : (rho b)^(rho b)≤M) (hm : M≤m) :
    let k := K b
    let N := ⌈k^6⌉₊
    k^(2*N+10) ≤ m^((3:ℝ)⁻¹) := by
  let k := K b
  let N := ⌈k^6⌉₊
  have hk : 2≤k := (basic hb).1
  have hk1 : 1≤k := by linarith
  have hk0 : 0<k := by linarith
  have hn : (N:ℝ)≤k^6+1 := (Nat.ceil_lt_add_one (by positivity : 0≤k^6)).le
  have hk6 : 1≤k^6 := one_le_pow₀ hk1
  have h630 : k^6≤k^30 := pow_le_pow_right₀ hk1 (by decide : 6≤30)
  have big : 4≤k^30 := by
    have : k^2≤k^30 := pow_le_pow_right₀ hk1 (by decide : 2≤30)
    nlinarith [mul_nonneg (by linarith : 0≤k-2) (by linarith : 0≤k+2)]
  have hexp : ((2*N+10:ℕ):ℝ)≤(30*(rho b))/3 := by
    change _≤30*k^30/3; push_cast; linarith
  calc
    k^(2*N+10) = k^((2*N+10:ℕ):ℝ) := by rw [Real.rpow_natCast]
    _ ≤ k^(30*(rho b)/3) := Real.rpow_le_rpow_of_exponent_le hk1 hexp
    _ = ((rho b)^(rho b))^((3:ℝ)⁻¹) := by
      change _=((k^30)^(rho b))^((3:ℝ)⁻¹)
      rw [← Real.rpow_natCast k 30, ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le]
      congr 1
    _ ≤ m^((3:ℝ)⁻¹) := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hk0.le 30) _) (hM.trans hm) (by norm_num)

theorem enters {b M : ℝ} {y : ℕ → ℝ} (hb : 0<b) (hy : ∀ n,0<y n)
    (orb : ∀ n,y (n+3)=(y (n+1)+y n)/(b*y (n+2)+y n))
    (hM : (rho b)^(rho b)≤M) (hm : M≤y 1)
    (ha : y 0≤y 1^((3:ℝ)⁻¹)) (hc : y 2≤y 1^((3:ℝ)⁻¹)) :
    y 4≤1 ∧ y 6≤1 ∧ (K b)^(2*⌈(K b)^6⌉₊+6)≤y 5 := by
  let k := K b
  let N := ⌈k^6⌉₊
  let h := y 1^((3:ℝ)⁻¹)
  change y 0≤h at ha
  change y 2≤h at hc
  have hk : 2≤k := (basic hb).1
  have hk1 : 1≤k := by linarith
  have hk0 : 0<k := by linarith
  have hpos : 0<h := Real.rpow_pos_of_pos (hy 1) _
  have cube : h^3=y 1 := by
    dsimp [h]; rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (hy 1).le]; norm_num
  have hlarge : k^(2*N+10)≤h := journal_threshold hb hM hm
  have h1 : 1≤h := (one_le_pow₀ hk1).trans hlarge
  have bk : b+1≤k := by have hh := (basic hb).2.1; change b+1≤k/2 at hh; linarith
  have bk' : 1≤b*k := by
    have hh := (basic hb).2.2.1
    have h0 := (div_le_iff₀ hb).1 hh
    change 1≤k/2*b at h0; nlinarith
  have h2k : k^2≤h := (pow_le_pow_right₀ hk1 (by omega : 2≤2*N+10)).trans hlarge
  have h3k : k^3≤h := (pow_le_pow_right₀ hk1 (by omega : 3≤2*N+10)).trans hlarge
  have hd (n : ℕ) : 0<b*y (n+2)+y n := by positivity [hy n, hy (n+2)]
  have first : h^2/k ≤ y 3 := by
    rw [orb 0]
    apply (div_le_div_iff₀ hk0 (hd 0)).2
    have hdsmall : b*y 2+y 0 ≤k*h := by nlinarith only [mul_le_mul_of_nonneg_left hc hb.le,ha,mul_le_mul_of_nonneg_right bk hpos.le]
    have hh := mul_le_mul_of_nonneg_left hdsmall (sq_nonneg h)
    have hh' := congrArg (fun t : ℝ => t*k) cube
    nlinarith only [hh,hh',mul_pos (hy 0) hk0]
  have bfirst : h≤b*y 3 := by
    have hF := (div_le_iff₀ hk0).1 first
    have hK := mul_le_mul_of_nonneg_left h2k hb.le
    have hbH : k≤b*h := by nlinarith only [hK,mul_le_mul_of_nonneg_right bk' hk0.le]
    have hA := mul_le_mul_of_nonneg_left hF hb.le
    have hB := mul_le_mul_of_nonneg_right hbH hpos.le
    exact le_of_mul_le_mul_right (by nlinarith only [hA,hB] : h*k≤b*y 3*k) hk0
  have low : y 4≤1 := by
    rw [orb 1]; apply (div_le_one (hd 1)).2
    change y 2+y 1≤b*y 3+y 1; linarith only [hc,bfirst]
  have next : h/k^2≤y 5 := by
    rw [orb 2]; apply (div_le_div_iff₀ (pow_pos hk0 _) (hd 2)).2
    have hden : b*y 4+y 2≤k*h := by
      have h1b := mul_le_mul_of_nonneg_left h1 hb.le
      nlinarith only [hc,mul_le_mul_of_nonneg_left low hb.le,h1b,mul_le_mul_of_nonneg_right bk hpos.le]
    have hF := (div_le_iff₀ hk0).1 first
    nlinarith only [mul_le_mul_of_nonneg_left hden hpos.le,
      mul_le_mul_of_nonneg_right hF hk0.le,mul_nonneg (hy 2).le (sq_nonneg k)]
  have hbudget : k^(2*N+6)≤y 5 := by
    apply le_trans _ next
    apply (le_div_iff₀ (pow_pos hk0 2)).2
    rw [← pow_add]
    exact (pow_le_pow_right₀ hk1 (by omega)).trans hlarge
  have hk5 : k≤y 5 := by
    calc k = k^1 := by simp
         _ ≤ _ := (pow_le_pow_right₀ hk1 (show 1≤2*N+6 by omega)).trans hbudget
  refine ⟨low,?_,hbudget⟩
  rw [orb 3]; apply (div_le_one (hd 3)).2
  change y 4+y 3≤b*y 5+y 3
  linarith only [low,bk',mul_le_mul_of_nonneg_left hk5 hb.le]

theorem eventually_separated {b M : ℝ} {y : ℕ → ℝ} (hb : 0<b) (hy : ∀ n,0<y n)
    (orb : ∀ n,y (n+3)=(y (n+1)+y n)/(b*y (n+2)+y n))
    (hM : (rho b)^(rho b)≤M) (hm : M≤y 1)
    (ha : y 0≤y 1^((3:ℝ)⁻¹)) (hc : y 2≤y 1^((3:ℝ)⁻¹)) :
    ∃ n₀ : ℕ, ∀ n≥n₀, y (2*n)≤T b ∧ V b≤y (2*n+1) := by
  let N := ⌈(K b)^6⌉₊
  let l := fun n => y (2*n+4)
  let H := fun n => y (2*n+5)
  obtain ⟨e0,e1,hB⟩ := enters hb hy orb hM hm ha hc
  have hH (n : ℕ) : H (n+1)=nextH b (l n) (H n) (l (n+1)) := by
    dsimp [H,l,nextH]
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.reduceAdd] using orb (2*n+4)
  have hL (n : ℕ) : l (n+2)=nextL b (H n) (l (n+1)) (H (n+1)) := by
    dsimp [H,l,nextL]
    simpa only [Nat.mul_add,Nat.mul_one,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using orb (2*n+5)
  have stable := finite_entry hb N (Nat.le_ceil _) (fun n => hy (2*n+4)) hH hL e0 e1 hB
  refine ⟨2*N+2,?_⟩
  intro n hn
  have h := stable (n-(2*N+2))
  dsimp only [l,H] at h
  rwa [show 2*(2*N+(n-(2*N+2)))+4=2*n by omega,
    show 2*(2*N+(n-(2*N+2)))+5=2*n+1 by omega] at h

end JournalSeparation
