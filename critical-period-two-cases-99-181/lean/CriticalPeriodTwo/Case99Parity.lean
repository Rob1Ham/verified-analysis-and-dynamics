import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

noncomputable section
open Set Filter Topology
namespace Case99Parity

def energy (x y : ℝ) : ℝ := max (max |x| |y|) |y-x|
theorem first_le (x y : ℝ) : |x| ≤ energy x y := (le_max_left ..).trans (le_max_left ..)
theorem second_le (x y : ℝ) : |y| ≤ energy x y := (le_max_right ..).trans (le_max_left ..)
theorem diff_le (x y : ℝ) : |y-x| ≤ energy x y := le_max_right ..
theorem energy_nonneg (x y : ℝ) : 0≤energy x y := (abs_nonneg _).trans (first_le ..)
theorem energy_le {x y e : ℝ} (h1 : |x|≤e) (h2 : |y|≤e) (h3 : |y-x|≤e) : energy x y≤e :=
  max_le (max_le h1 h2) h3

def logSum (c p u : ℝ) := Real.log (c+p*Real.exp u)
def weight (c p u : ℝ) := p*Real.exp u / (c+p*Real.exp u)

theorem weight_range {c p : ℝ} (hc : 0<c) (hp : 0<p) (u : ℝ) :
    0<weight c p u ∧ weight c p u<1 := by
  dsimp [weight]
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩

theorem hasDeriv_logSum {c p : ℝ} (hc : 0<c) (hp : 0<p) (u : ℝ) :
    HasDerivAt (logSum c p) (weight c p u) u := by
  unfold logSum weight
  simpa only [mul_one] using
    (((Real.hasDerivAt_exp u).const_mul p).const_add c).log (by positivity)

theorem secant {c p : ℝ} (hc : 0<c) (hp : 0<p) (x y : ℝ) :
    ∃ z ∈ Icc (min x y) (max x y),
      logSum c p y-logSum c p x = weight c p z*(y-x) := by
  have h (a b : ℝ) (hab : a<b) :
      ∃ z∈Ioo a b, logSum c p b - logSum c p a = weight c p z*(b-a) := by
    have hc' : Continuous (logSum c p) := continuous_iff_continuousAt.mpr fun u =>
      (hasDeriv_logSum hc hp u).continuousAt
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hab hc'.continuousOn
      (fun u _ => hasDeriv_logSum hc hp u)
    exact ⟨z,hz,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · obtain ⟨z,hz,he⟩ := h x y hxy
    exact ⟨z,by simpa [min_eq_left hxy.le,max_eq_right hxy.le] using (Ioo_subset_Icc_self hz),he⟩
  · exact ⟨x,by simp,by simp⟩
  · obtain ⟨z,hz,he⟩ := h y x hyx
    exact ⟨z,by simpa [min_eq_right hyx.le,max_eq_left hyx.le] using (Ioo_subset_Icc_self hz),by linarith⟩

theorem compact_weights {c p E : ℝ} (hc : 0<c) (hp : 0<p) :
    ∃ η, 0<η ∧ η≤1/2 ∧ ∀ u∈Icc (-E) E, η≤weight c p u ∧ η≤1-weight c p u := by
  let D := c+p*Real.exp E
  let η := min (1/2) (min (p*Real.exp (-E)/D) (c/D))
  have hD : 0<D := by dsimp [D]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  refine ⟨η,hη,min_le_left ..,?_⟩
  intro u hu
  have hden : 0<c+p*Real.exp u := by positivity
  have leD : c+p*Real.exp u ≤ D := by dsimp [D]; gcongr; exact hu.2
  have numerator : p*Real.exp (-E) ≤ p*Real.exp u := by gcongr; exact hu.1
  have η1 : η ≤ p*Real.exp (-E)/D := (min_le_right ..).trans (min_le_left ..)
  have η2 : η ≤ c/D := (min_le_right ..).trans (min_le_right ..)
  constructor
  · exact η1.trans (div_le_div₀ (by positivity) numerator hden leD)
  · have id : 1-weight c p u = c/(c+p*Real.exp u) := by unfold weight; field_simp; ring
    rw [id]
    exact η2.trans (div_le_div_of_nonneg_left hc.le hden leD)

def lr (t : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (t (n+2)/t n)

def Orbit (p : ℝ) (t : ℕ → ℝ) : Prop :=
    ∀ n, t (n+3) = (t n+t (n+1))/(p*t (n+2)+(1-p)*t n)

theorem ratio_of_five {a b c d e p : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hp : 0<p) (hs : 0<1-p)
    (hD : d=(a+b)/(p*c+(1-p)*a)) (hE : e=(b+c)/(p*d+(1-p)*b)) :
    e/c = ((d/b)/(c/a))*(((1-p)+p*(c/a))/((1-p)+p*(d/b))) *
        (((b/a)+(c/a))/(1+b/a)) := by
  have hr := (eq_div_iff (by positivity)).mp hD
  rw [hE]
  field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt hc,ne_of_gt hd,
    (show 0<p*d+(1-p)*b by positivity).ne',
    (show 0<(1-p)+p*(d/b) by positivity).ne',
    (show 0<1+b/a by positivity).ne']
  linear_combination -(b*(1-p)+p*d)*hr

theorem log_update {a b c d e p : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) (hp : 0<p) (hs : 0<1-p)
    (hD : d=(a+b)/(p*c+(1-p)*a)) (hE : e=(b+c)/(p*d+(1-p)*b)) :
    let X := Real.log (c/a)
    let Y := Real.log (d/b)
    let Z := Real.log (e/c)
    ∃ u∈Icc (min X Y) (max X Y), ∃ v∈Icc (min 0 X) (max 0 X),
      Z = (1-weight (1-p) p u)*(Y-X)+weight (b/a) 1 v*X := by
  dsimp only
  let X := Real.log (c/a)
  let Y := Real.log (d/b)
  obtain ⟨u,hu,h1⟩ := secant hs hp X Y
  have hba : 0<b/a := by positivity
  obtain ⟨v,hv,h2⟩ := secant hba (by norm_num : (0:ℝ)<1) 0 X
  refine ⟨u,hu,v,hv,?_⟩
  have hr := ratio_of_five ha hb hc hd hp hs hD hE
  have hr' := congrArg Real.log hr
  have heX : Real.exp X=c/a := Real.exp_log (by positivity)
  have heY : Real.exp Y=d/b := Real.exp_log (by positivity)
  simp only [logSum,heX,heY,Real.exp_zero,one_mul,mul_one,sub_zero] at h1 h2
  rw [add_comm (1:ℝ) (b/a)] at hr'
  simp (disch := positivity) only [Real.log_mul,Real.log_div] at hr'
  dsimp [X,Y] at h1 h2
  simp (disch := positivity) only [Real.log_div] at h1 h2 ⊢
  linarith

end Case99Parity
namespace Case99Parity.Estimates

/-- The two strict gains used on a compact positive orbit. Here X and Y are
successive logarithmic same-parity ratios and E bounds the three differences. -/
theorem log_ratio_contraction {X Y E α l ε : ℝ}
    (hX : |X| ≤ E) (hY : |Y| ≤ E) (hD : |Y-X| ≤ E)
    (hε : 0 ≤ ε) (ha : ε ≤ α) (ha' : ε ≤ 1-α)
    (hl : ε ≤ l) (hl' : ε ≤ 1-l) :
    let Z := (1-α)*(Y-X)+l*X
    |Z| ≤ (1-ε^2)*E ∧ |Z-Y| ≤ (1-ε^2)*E := by
  dsimp
  have E0 := (abs_nonneg X).trans hX
  have α0 := hε.trans ha
  have α1 := hε.trans ha'
  have l0 := hε.trans hl
  have l1 := hε.trans hl'
  have convex (a b x y : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
      (hx : |x| ≤ E) (hy : |y| ≤ E) :
      |a*x+b*y| ≤ (a+b)*E := by
    calc |a*x+b*y| ≤ |a*x|+|b*y| := abs_add_le _ _
         _ = a*|x|+b*|y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
         _ ≤ (a+b)*E := by rw [add_mul]; gcongr
  have gain (a b : ℝ) (ea : ε ≤ a) (eb : ε ≤ b) : ε^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul ea eb hε (hε.trans ea)
  constructor
  · have hA := convex (1-α) α Y X α1 α0 hY hX
    have hA' : |(1-α)*Y+α*X| ≤ E := by linarith
    have hC : |(1-α)*(Y-X)| ≤ (1-α)*E := by
      rw [abs_mul, abs_of_nonneg α1]; gcongr
    calc |(1-α)*(Y-X)+l*X| = |l*((1-α)*Y+α*X)+(1-l)*((1-α)*(Y-X))| := by congr 1; ring
         _ ≤ |l*((1-α)*Y+α*X)|+|(1-l)*((1-α)*(Y-X))| := abs_add_le _ _
         _ ≤ l*E+(1-l)*((1-α)*E) := by
           rw [abs_mul, abs_mul, abs_of_nonneg l0, abs_of_nonneg l1]; gcongr
         _ ≤ (1-ε^2)*E := by nlinarith [mul_nonneg (sub_nonneg.mpr (gain (1-l) α hl' ha)) E0]
  · have hB := convex α (1-α) Y X α0 α1 hY hX
    have hB' : |α*Y+(1-α)*X| ≤ E := by linarith
    have hD' : |X-Y| ≤ E := by rwa [abs_sub_comm]
    calc |(1-α)*(Y-X)+l*X-Y| = |l*α*(X-Y) + (1-l)*(-(α*Y+(1-α)*X))| := by congr 1; ring
         _ ≤ |l*α*(X-Y)|+|(1-l)*(-(α*Y+(1-α)*X))| := abs_add_le _ _
         _ ≤ l*α*E+(1-l)*E := by
           simp only [abs_mul, abs_of_nonneg l0, abs_of_nonneg α0, abs_of_nonneg l1, abs_neg]
           gcongr
         _ ≤ (1-ε^2)*E := by nlinarith [mul_nonneg (sub_nonneg.mpr (gain l (1-α) hl ha')) E0]

/-- A single reduced coordinate gives a strict two-coordinate bound at the
next step, even when its interpolation weight approaches either endpoint. -/
theorem propagate_reduced_coordinate {Y Z E η κ β t : ℝ}
    (hY : |Y| ≤ E) (hZ : |Z| ≤ (1-κ)*E) (hD : |Z-Y| ≤ E)
    (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hb : η ≤ β) (hb' : η ≤ 1-β) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let V := (1-β)*(Z-Y)+t*Y
    |V| ≤ (1-η*κ)*E ∧ |V-Z| ≤ (1-η*κ)*E := by
  dsimp
  have E0 := (abs_nonneg Y).trans hY
  have b0 := hη.trans hb
  have b1 := hη.trans hb'
  have t1 : 0 ≤ 1-t := by linarith
  have teta : η*κ ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hκ')]
  have end1 : |(1-β)*Z+β*Y| ≤ (1-η*κ)*E := by
    calc |(1-β)*Z+β*Y| ≤ |(1-β)*Z|+|β*Y| := abs_add_le _ _
         _ ≤ (1-β)*((1-κ)*E)+β*E := by
           rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg b1]; gcongr
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') hκ) E0]
  have end2 : |(1-β)*(Z-Y)| ≤ (1-η*κ)*E := by
    rw [abs_mul, abs_of_nonneg b1]
    exact mul_le_mul (by linarith) hD (abs_nonneg _) (by nlinarith)
  have end3 : |β*(Y-Z)| ≤ (1-η*κ)*E := by
    rw [abs_mul, abs_of_nonneg b0, abs_sub_comm Y Z]
    exact mul_le_mul (by linarith) hD (abs_nonneg _) (by nlinarith)
  have end4 : |-(1-β)*Y-β*Z| ≤ (1-η*κ)*E := by
    calc |-(1-β)*Y-β*Z| = |(1-β)*Y+β*Z| := by rw [← abs_neg ((1-β)*Y+β*Z)]; congr 1; ring
         _ ≤ |(1-β)*Y|+|β*Z| := abs_add_le _ _
         _ ≤ (1-β)*E+β*((1-κ)*E) := by
           rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg b1]; gcongr
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) hκ) E0]
  have combine (A B : ℝ) (hA : |A| ≤ (1-η*κ)*E) (hB : |B| ≤ (1-η*κ)*E) :
      |t*A+(1-t)*B| ≤ (1-η*κ)*E := by
    calc |t*A+(1-t)*B| ≤ |t*A|+|(1-t)*B| := abs_add_le _ _
         _ ≤ t*((1-η*κ)*E)+(1-t)*((1-η*κ)*E) := by
           rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg t1]; gcongr
         _ = _ := by ring
  constructor
  · convert combine _ _ end1 end2 using 2; ring
  · convert combine _ _ end3 end4 using 2; ring

end Case99Parity.Estimates
namespace Case99Parity
open Set

theorem step_weights {p : ℝ} (hp : 0<p) (hs : 0<1-p)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit p t) (n : ℕ) :
    ∃ u∈Icc (min (lr t n) (lr t (n+1))) (max (lr t n) (lr t (n+1))),
    ∃ v∈Icc (min 0 (lr t n)) (max 0 (lr t n)),
    lr t (n+2) = (1-weight (1-p) p u)*(lr t (n+1)-lr t n) +
      weight (t (n+1)/t n) 1 v*lr t n := by
  exact log_update (ht n) (ht (n+1)) (ht (n+2)) (ht (n+3)) (ht (n+4)) hp hs (h n) (h (n+1))

theorem weighted_gain {X Y α l : ℝ}
    (ha : 0≤α) (ha' : α≤1) (hl : 0≤l) (hl' : l≤1) :
    let Z := (1-α)*(Y-X)+l*X
    |Z|≤(1-(1-l)*α)*energy X Y ∧ energy Y Z≤energy X Y := by
  let E := energy X Y
  have hE := energy_nonneg X Y
  have hX := first_le X Y
  have hY := second_le X Y
  have hD := diff_le X Y
  have q (r s x y : ℝ) (hr : 0≤r) (hs : 0≤s) :
      |r*x+s*y|≤r*|x|+s*|y| := by
    simpa only [abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] using abs_add_le (r*x) (s*y)
  have A : |(1-α)*Y+α*X|≤E := by
    calc _ ≤ (1-α)*|Y|+α*|X| := q _ _ _ _ (by linarith) ha
         _ ≤ (1-α)*E+α*E := by gcongr
         _ = E := by ring
  have C : |(1-α)*(Y-X)|≤(1-α)*E := by rw [abs_mul,abs_of_nonneg (by linarith : 0≤1-α)]; gcongr
  have g1 : |(1-α)*(Y-X)+l*X| ≤ (1-(1-l)*α)*E := by
    calc _ = |l*((1-α)*Y+α*X)+(1-l)*((1-α)*(Y-X))| := by congr 1; ring
         _ ≤ l*|(1-α)*Y+α*X|+(1-l)*|(1-α)*(Y-X)| := q _ _ _ _ hl (by linarith)
         _ ≤ l*E+(1-l)*((1-α)*E) := by gcongr
         _ = _ := by ring
  have g2 := Case99Parity.Estimates.log_ratio_contraction (ε:=0) hX hY hD (le_refl _) ha (by linarith) hl (by linarith)
  dsimp only at g2 ⊢
  exact ⟨g1,energy_le hY (by simpa using g2.1) (by simpa using g2.2)⟩

theorem energy_monotone {p : ℝ} (hp : 0<p) (hs : 0<1-p)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit p t) :
    Antitone (fun n => energy (lr t n) (lr t (n+1))) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨u,_,v,_,hz⟩ := step_weights hp hs ht h n
  have a := weight_range hs hp u
  have l := weight_range (div_pos (ht (n+1)) (ht n)) (by norm_num : (0:ℝ)<1) v
  change energy (lr t (n+1)) (lr t (n+2)) ≤ energy (lr t n) (lr t (n+1))
  rw [hz]
  exact (weighted_gain a.1.le a.2.le l.1.le l.2.le).2

def height (t : ℕ → ℝ) (n : ℕ) := t (n+1)/t n

theorem height_pair {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (n : ℕ) (E : ℝ) (hX : |lr t n|≤E) :
    Real.exp (-E/2)≤height t n ∨ Real.exp (-E/2)≤height t (n+1) := by
  by_contra! hh
  have hprod := mul_lt_mul_of_pos_right hh.1 (show 0<height t (n+1) from div_pos (ht _) (ht _))
  have hprod' := mul_lt_mul_of_pos_left hh.2 (Real.exp_pos (-E/2))
  have lower := Real.exp_le_exp.mpr (abs_le.mp hX).1
  rw [lr,Real.exp_log (div_pos (ht _) (ht _))] at lower
  have eq : height t n * height t (n+1) = t (n+2)/t n := by
    unfold height; field_simp [(ht n).ne',(ht (n+1)).ne']
  rw [eq] at hprod
  rw [← Real.exp_add,show (-E/2)+(-E/2)= -E by ring] at hprod'
  linarith

theorem height_gain {H M h v : ℝ} (hH : 0<H) (hM : 0<M) (hlo : H≤h) (hhi : Real.exp v ≤ M) :
    H/(H+M) ≤ 1-weight h 1 v := by
  have hh := hH.trans_le hlo
  unfold weight
  rw [one_mul,show 1-Real.exp v/(h+Real.exp v)=h/(h+Real.exp v) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hlo hhi (Real.exp_nonneg _) (le_of_lt hh)]

theorem triple_decay {p : ℝ} (hp : 0<p) (hs : 0<1-p)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit p t) :
    let e := fun n => energy (lr t n) (lr t (n+1))
    ∃ q, 0<q ∧ q<1 ∧ ∀ n, e (n+3)≤q*e n := by
  let R := lr t
  let e := fun n => energy (R n) (R (n+1))
  change ∃ q, 0<q ∧ q<1 ∧ ∀ n, e (n+3)≤q*e n
  have hm : Antitone e := energy_monotone hp hs ht h
  have hE := energy_nonneg (R 0) (R (0+1))
  have hx (i : ℕ) : |R i| ≤ e 0 := (first_le ..).trans (hm (Nat.zero_le i))
  obtain ⟨η,hη,hη',hbnd⟩ := compact_weights hs hp (E:=e 0)
  let H := Real.exp (-(e 0)/2)
  let M := Real.exp (e 0)
  let δ := H/(H+M)
  let κ := η*δ
  let q := 1-η*κ
  have hH : 0<H := Real.exp_pos _
  have hM : 0<M := Real.exp_pos _
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ<1 := (div_lt_one (by positivity)).2 (by linarith)
  have hκ : 0<κ := mul_pos hη hδ
  have hκ' : κ≤1 := by dsimp [κ]; nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hδ'.le)]
  have hq : 0<q := by dsimp [q]; nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hκ')]
  have hq' : q<1 := sub_lt_self _ (mul_pos hη hκ)
  refine ⟨q,hq,hq',?_⟩
  have uBounds (n : ℕ) {u : ℝ}
      (hu : u∈Icc (min (R n) (R (n+1))) (max (R n) (R (n+1)))) :
      η≤weight (1-p) p u ∧ η≤1-weight (1-p) p u :=
    hbnd u ⟨(le_min (abs_le.mp (hx n)).1 (abs_le.mp (hx (n+1))).1).trans hu.1,
      hu.2.trans (max_le (abs_le.mp (hx n)).2 (abs_le.mp (hx (n+1))).2)⟩
  have two (n : ℕ) (hh : H≤height t n) : e (n+2) ≤ q*e n := by
    obtain ⟨u,hu,v,hv,hz⟩ := step_weights hp hs ht h n
    let α := weight (1-p) p u
    let l := weight (height t n) 1 v
    have ha := uBounds n hu
    have hl0 : 0<l := (weight_range (div_pos (ht (n+1)) (ht n)) (by norm_num) v).1
    have hl1 : l<1 := (weight_range (div_pos (ht (n+1)) (ht n)) (by norm_num) v).2
    have hα0 := (weight_range hs hp u).1
    have hα1 := (weight_range hs hp u).2
    have hLamb : δ≤1-l := height_gain hH hM hh (Real.exp_le_exp.mpr
      (hv.2.trans (max_le (by exact hE) (abs_le.mp (hx n)).2)))
    have hz' : R (n+2)=(1-α)*(R (n+1)-R n)+l*R n := hz
    have gain := (weighted_gain (X:=R n) (Y:=R (n+1)) hα0.le hα1.le hl0.le hl1.le).1
    have bound : |R (n+2)|≤(1-κ)*e n := by
      rw [hz']
      refine gain.trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg ..))
      exact sub_le_sub_left (mul_le_mul ha.1 hLamb hδ.le hα0.le |>.trans_eq (mul_comm ..)) 1
    obtain ⟨u',hu',v',_,hv'⟩ := step_weights hp hs ht h (n+1)
    have hb := uBounds (n+1) hu'
    have hl' := weight_range (div_pos (ht (n+1+1)) (ht (n+1))) (by norm_num : (0:ℝ)<1) v'
    have hvv := Case99Parity.Estimates.propagate_reduced_coordinate
      (second_le (R n) (R (n+1))) bound
      ((diff_le (R (n+1)) (R (n+2))).trans (hm (Nat.le_succ n)))
      hη.le hκ.le hκ' hb.1 hb.2 hl'.1.le hl'.2.le
    change R (n+3) = _ at hv'
    dsimp only at hvv
    apply energy_le
    · refine bound.trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg ..))
      dsimp [q]
      nlinarith [mul_nonneg (show 0≤1-η by linarith) hκ.le]
    · rw [hv']; exact hvv.1
    · rw [hv']; exact hvv.2
  intro n
  rcases height_pair ht n (e 0) (hx n) with hf|hl
  · exact (hm (show n+2≤n+3 by omega)).trans (two n hf)
  · exact (two (n+1) hl).trans (mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) hq.le)

theorem geometric {e : ℕ → ℝ} (he : ∀ n, 0≤e n) (hm : Antitone e)
    {q : ℝ} (hq : 0<q) (hq' : q<1) (hd : ∀ n, e (n+3)≤q*e n) :
    ∃ A r : ℝ, 0≤A ∧ 0<r ∧ r<1 ∧ ∀ n, e n≤A*r^n := by
  let r := q ^ ((3:ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos hq _
  have hr' : r<1 := Real.rpow_lt_one hq.le hq' (by norm_num)
  have hr3 : r^3=q := Real.rpow_inv_natCast_pow (n:=3) hq.le (by decide)
  let A := e 0/r^2
  have hA : 0≤A := div_nonneg (he 0) (sq_nonneg _)
  have heq : A*r^2=e 0 := div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
  refine ⟨A,r,hA,hr,hr',?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h3 : n<3
    · exact (hm (Nat.zero_le n)).trans (heq ▸ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr'.le (by omega : n≤2)) hA)
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
      calc e (m+3) ≤ q*e m := hd m
           _ ≤ q*(A*r^m) := mul_le_mul_of_nonneg_left (ih m (by omega)) hq.le
           _ = A*r^(m+3) := by rw [pow_add,hr3]; ring

theorem parity_limits {p : ℝ} (hp : 0<p) (hs : 0<1-p) {t : ℕ → ℝ}
    (ht : ∀ n, 0<t n) (h : Orbit p t) :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ Tendsto (fun k => t (2*k)) atTop (𝓝 u) ∧
      Tendsto (fun k => t (2*k+1)) atTop (𝓝 v) ∧ u*v=u+v := by
  obtain ⟨q,hq,hq',hdec⟩ := triple_decay hp hs ht h
  obtain ⟨A,r,hA,hr,hr',hgeom⟩ := geometric (fun _ => energy_nonneg ..)
    (energy_monotone hp hs ht h) hq hq' hdec
  have limit (j : ℕ) : ∃ v:ℝ, 0<v ∧ Tendsto (fun k => t (2*k+j)) atTop (𝓝 v) := by
    let s := fun k : ℕ => Real.log (t (2*k+j))
    have hc : CauchySeq s := by
      apply cauchySeq_of_le_geometric r A hr'
      intro k
      have eq : dist (s k) (s (k+1)) = |lr t (2*k+j)| := by
        unfold s lr
        rw [Real.dist_eq,Real.log_div (ht _).ne' (ht _).ne',abs_sub_comm]
        rw [show 2*(k+1)+j=2*k+j+2 by omega]
      rw [eq]
      exact (first_le ..).trans ((hgeom (2*k+j)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr'.le (by omega : k≤2*k+j)) hA))
    obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨Real.exp L,Real.exp_pos _,?_⟩
    simpa (disch := exact ht _) only [Function.comp_def,s,Real.exp_log] using
      (Real.continuous_exp.continuousAt.tendsto.comp hL)
  obtain ⟨u,hu,he⟩ := limit 0
  simp only [Nat.add_zero] at he
  obtain ⟨v,hv,ho⟩ := limit 1
  refine ⟨u,v,hu,hv,he,ho,?_⟩
  have he' : Tendsto (fun k => t (2*k+2)) atTop (𝓝 u) := by
    simpa [Nat.mul_add] using ((tendsto_add_atTop_iff_nat 1).2 he)
  have ho' : Tendsto (fun k => t (2*k+3)) atTop (𝓝 v) := by
    simpa [Nat.mul_add,Nat.add_assoc] using ((tendsto_add_atTop_iff_nat 1).2 ho)
  have den (n : ℕ) : 0<p*t (n+2)+(1-p)*t n := add_pos (mul_pos hp (ht _)) (mul_pos hs (ht _))
  have hrec (k : ℕ) : t (2*k+3)*(p*t (2*k+2)+(1-p)*t (2*k))=t (2*k)+t (2*k+1) :=
    (eq_div_iff (den _).ne').mp (h _)
  have hlim := ho'.mul ((he'.const_mul p).add (he.const_mul (1-p)))
  have heq := tendsto_nhds_unique (hlim.congr (fun k => hrec k)) (he.add ho)
  linear_combination heq

end Case99Parity
