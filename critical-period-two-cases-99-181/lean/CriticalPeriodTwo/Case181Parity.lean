import CriticalPeriodTwo.Case99Parity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Logarithmic Same-Parity Contraction for Critical Cases 99 and 181

The normalized recurrence studied here is

    t (n+3) = (s + t n + t (n+1)) / (p * t (n+2) + (1-p) * t n),   0 < p < 1,  s ≥ 0.

For `s = 0` it specializes to `Case99Parity.Orbit p` (`Case99Parity.lean`).
For general `s ≥ 0`:
* `ratio_of_five` establishes the five-term identity with modified height `H = (s + b) / a`;
* `height_pair` shows that at least one of two consecutive modified heights is at least `exp (-E/2)`;
* `triple_decay` proves the three-step contraction with explicit constant `rate p E₀`;
* `tsum_abs_lr_le` and `parity_limits_enclosure` prove the explicit `ℓ¹` sum bound
  `∑' n, |X n| ≤ 3 E₀ / (1 - q)` and logarithmic limit enclosure.
-/

noncomputable section
open Set Filter Topology
namespace Case181Parity
open Case99Parity

/-- The normalized recurrence with constant term `s` in the numerator. -/
def Orbit (s p : ℝ) (t : ℕ → ℝ) : Prop :=
    ∀ n, t (n+3) = (s+t n+t (n+1))/(p*t (n+2)+(1-p)*t n)

/-- For `s = 0` this is the recurrence of the case-99 development. -/
theorem orbit_zero_iff (p : ℝ) (t : ℕ → ℝ) : Orbit 0 p t ↔ Case99Parity.Orbit p t := by
  unfold Orbit Case99Parity.Orbit
  simp only [zero_add]

/-- The five-term identity. With `r = c/a`, `v = d/b` and the modified height
`H = (s+b)/a`:  `e/c = (v/r) * ((1-p+p r)/(1-p+p v)) * ((H+r)/(1+H))`. -/
theorem ratio_of_five {a b c d e p s : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s)
    (hD : d=(s+a+b)/(p*c+(1-p)*a)) (hE : e=(s+b+c)/(p*d+(1-p)*b)) :
    e/c = ((d/b)/(c/a))*(((1-p)+p*(c/a))/((1-p)+p*(d/b))) *
        ((((s+b)/a)+(c/a))/(1+(s+b)/a)) := by
  have hr := (eq_div_iff (by positivity)).mp hD
  have h1 : 0<p*d+(1-p)*b := by positivity
  have h2 : 0<(1-p)+p*(d/b) := by positivity
  have h3 : 0<1+(s+b)/a := by positivity
  have h4 : 0<a+(s+b) := by positivity
  rw [hE]
  field_simp
  linear_combination (-(b*(1-p)+p*d))*hr

/-- The exact identity `Z = (1-α)(Y-X) + ℓ X` for three consecutive
logarithmic same-parity ratios; `α` is a secant slope of `log (1-p+p e^u)` and
`ℓ` a secant slope of `log (H+e^u)` with `H = (s+b)/a`. -/
theorem log_update {a b c d e p s : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s)
    (hD : d=(s+a+b)/(p*c+(1-p)*a)) (hE : e=(s+b+c)/(p*d+(1-p)*b)) :
    let X := Real.log (c/a)
    let Y := Real.log (d/b)
    let Z := Real.log (e/c)
    ∃ u∈Icc (min X Y) (max X Y), ∃ v∈Icc (min 0 X) (max 0 X),
      Z = (1-weight (1-p) p u)*(Y-X)+weight ((s+b)/a) 1 v*X := by
  dsimp only
  let X := Real.log (c/a)
  let Y := Real.log (d/b)
  obtain ⟨u,hu,h1⟩ := secant hs hp X Y
  have hH : 0<(s+b)/a := by positivity
  obtain ⟨v,hv,h2⟩ := secant hH (by norm_num : (0:ℝ)<1) 0 X
  refine ⟨u,hu,v,hv,?_⟩
  have hr := ratio_of_five ha hb hc hd hp hs hs0 hD hE
  have hr' := congrArg Real.log hr
  have heX : Real.exp X=c/a := Real.exp_log (by positivity)
  have heY : Real.exp Y=d/b := Real.exp_log (by positivity)
  simp only [logSum,heX,heY,Real.exp_zero,one_mul,mul_one,sub_zero] at h1 h2
  have q1 : 0<(1-p)+p*(c/a) := by positivity
  have q2 : 0<(1-p)+p*(d/b) := by positivity
  have q3 : 0<(s+b)/a+c/a := by positivity
  have q4 : 0<1+(s+b)/a := by positivity
  have q5 : 0<d/b := by positivity
  have q6 : 0<c/a := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div q5.ne' q6.ne', Real.log_div q1.ne' q2.ne', Real.log_div q3.ne' q4.ne'] at hr'
  rw [add_comm ((s+b)/a) 1] at h2
  change Real.log (e/c) = (1-weight (1-p) p u)*(Y-X)+weight ((s+b)/a) 1 v*X
  change Real.log ((1-p)+p*(d/b)) - Real.log ((1-p)+p*(c/a)) = weight (1-p) p u*(Y-X) at h1
  change Real.log ((s+b)/a+c/a) - Real.log (1+(s+b)/a) = weight ((s+b)/a) 1 v*X at h2
  have eX : Real.log (c/a) = X := rfl
  have eY : Real.log (d/b) = Y := rfl
  rw [eX, eY] at hr'
  linarith

theorem step_weights {s p : ℝ} (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit s p t) (n : ℕ) :
    ∃ u∈Icc (min (lr t n) (lr t (n+1))) (max (lr t n) (lr t (n+1))),
    ∃ v∈Icc (min 0 (lr t n)) (max 0 (lr t n)),
    lr t (n+2) = (1-weight (1-p) p u)*(lr t (n+1)-lr t n) +
      weight ((s+t (n+1))/t n) 1 v*lr t n := by
  exact log_update (ht n) (ht (n+1)) (ht (n+2)) (ht (n+3)) hp hs hs0 (h n) (h (n+1))

/-- A weighted mean of two numbers is bounded by the weighted mean of their
absolute values. -/
theorem abs_mix {w P Q : ℝ} (hw : 0≤w) (hw' : w≤1) :
    |w*P+(1-w)*Q| ≤ w*|P|+(1-w)*|Q| := by
  calc |w*P+(1-w)*Q| ≤ |w*P|+|(1-w)*Q| := abs_add_le _ _
    _ = w*|P|+(1-w)*|Q| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (show (0:ℝ) ≤ 1-w by linarith)]

/-- One-step convex decompositions and bounds for `Z = (1-a)(Y-X) + l X`
with `a, l ∈ [0,1]` and `E = energy X Y`. -/
theorem one_step {X Y a l : ℝ} (ha : 0≤a) (ha' : a≤1) (hl : 0≤l) (hl' : l≤1) :
    let Z := (1-a)*(Y-X)+l*X
    Z = l*((1-a)*Y+a*X)+(1-l)*((1-a)*(Y-X)) ∧
    Z-Y = l*(a*(X-Y))+(1-l)*(-(a*Y+(1-a)*X)) ∧
    |Z| ≤ (1-a*(1-l))*energy X Y ∧
    |Z-Y| ≤ (1-l*(1-a))*energy X Y ∧
    energy Y Z ≤ energy X Y := by
  intro Z
  have hX := first_le X Y
  have hY := second_le X Y
  have hD := diff_le X Y
  have hE := energy_nonneg X Y
  set E := energy X Y
  have d1 : Z = l*((1-a)*Y+a*X)+(1-l)*((1-a)*(Y-X)) := by simp only [Z]; ring
  have d2 : Z-Y = l*(a*(X-Y))+(1-l)*(-(a*Y+(1-a)*X)) := by simp only [Z]; ring
  have m1 : |(1-a)*Y+a*X| ≤ E := by
    have := abs_mix (P:=X) (Q:=Y) ha ha'
    rw [show (1-a)*Y+a*X = a*X+(1-a)*Y by ring]
    nlinarith [mul_le_mul_of_nonneg_left hX ha, mul_le_mul_of_nonneg_left hY (sub_nonneg.2 ha')]
  have m2 : |a*Y+(1-a)*X| ≤ E := by
    have := abs_mix (P:=Y) (Q:=X) ha ha'
    nlinarith [mul_le_mul_of_nonneg_left hY ha, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ha')]
  have m3 : |(1-a)*(Y-X)| ≤ (1-a)*E := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ha')]
    exact mul_le_mul_of_nonneg_left hD (sub_nonneg.2 ha')
  have m4 : |a*(X-Y)| ≤ a*E := by
    rw [abs_mul, abs_of_nonneg ha, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hD ha
  have bZ : |Z| ≤ (1-a*(1-l))*E := by
    rw [d1]
    refine (abs_mix hl hl').trans ?_
    nlinarith [mul_le_mul_of_nonneg_left m1 hl, mul_le_mul_of_nonneg_left m3 (sub_nonneg.2 hl')]
  have bZY : |Z-Y| ≤ (1-l*(1-a))*E := by
    rw [d2]
    refine (abs_mix hl hl').trans ?_
    rw [abs_neg]
    nlinarith [mul_le_mul_of_nonneg_left m4 hl, mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hl')]
  refine ⟨d1, d2, bZ, bZY, energy_le hY ?_ ?_⟩
  · exact bZ.trans (by nlinarith [mul_nonneg ha (sub_nonneg.2 hl')])
  · exact bZY.trans (by nlinarith [mul_nonneg hl (sub_nonneg.2 ha')])

/-- The quantity `E n = max (|X n|, |X (n+1)|, |X (n+1) - X n|)` never increases. -/
theorem energy_monotone {s p : ℝ} (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit s p t) :
    Antitone (fun n => energy (lr t n) (lr t (n+1))) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨u,_,v,_,hz⟩ := step_weights hp hs hs0 ht h n
  have a := weight_range hs hp u
  have l := weight_range (div_pos (add_pos_of_nonneg_of_pos hs0 (ht (n+1))) (ht n))
    (by norm_num : (0:ℝ)<1) v
  change energy (lr t (n+1)) (lr t (n+2)) ≤ energy (lr t n) (lr t (n+1))
  rw [hz]
  exact (weighted_gain a.1.le a.2.le l.1.le l.2.le).2

/-- The modified height `(s + t (n+1)) / t n`. -/
def height (s : ℝ) (t : ℕ → ℝ) (n : ℕ) := (s+t (n+1))/t n

theorem height_pos {s : ℝ} (hs0 : 0≤s) {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (n : ℕ) :
    0<height s t n :=
  div_pos (add_pos_of_nonneg_of_pos hs0 (ht (n+1))) (ht n)

/-- The modified height dominates the height `t (n+1) / t n` of the case `s = 0`. -/
theorem height_ge {s : ℝ} (hs0 : 0≤s) {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (n : ℕ) :
    Case99Parity.height t n ≤ height s t n := by
  unfold height Case99Parity.height
  exact div_le_div_of_nonneg_right (by linarith) (ht n).le

/-- Of two consecutive modified heights, one is at least `exp (-E/2)`. -/
theorem height_pair {s : ℝ} (hs0 : 0≤s) {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (n : ℕ) (E : ℝ)
    (hX : |lr t n|≤E) :
    Real.exp (-E/2)≤height s t n ∨ Real.exp (-E/2)≤height s t (n+1) :=
  (Case99Parity.height_pair ht n E hX).imp
    (fun h => h.trans (height_ge hs0 ht n)) (fun h => h.trans (height_ge hs0 ht (n+1)))

/-- Lower bound for both `α` and `1-α` on `[-E, E]`. -/
def eta (p E : ℝ) : ℝ :=
  min (1/2) (min (p*Real.exp (-E)/((1-p)+p*Real.exp E)) ((1-p)/((1-p)+p*Real.exp E)))

/-- Lower bound for `1-ℓ` at a good step. -/
def delta (E : ℝ) : ℝ := Real.exp (-E/2)/(Real.exp (-E/2)+Real.exp E)

/-- Three-step contraction factor `q = 1 - η² δ`. -/
def rate (p E : ℝ) : ℝ := 1-eta p E^2*delta E

theorem eta_pos {p E : ℝ} (hp : 0<p) (hs : 0<1-p) : 0<eta p E := by
  unfold eta; positivity

theorem eta_le_half (p E : ℝ) : eta p E ≤ 1/2 := min_le_left ..

theorem delta_pos (E : ℝ) : 0<delta E := by unfold delta; positivity

theorem delta_lt_one (E : ℝ) : delta E<1 := by
  unfold delta
  exact (div_lt_one (by positivity)).2 (by linarith [Real.exp_pos E])

theorem rate_pos {p E : ℝ} (hp : 0<p) (hs : 0<1-p) : 0<rate p E := by
  have h1 := eta_pos (E:=E) hp hs
  have h2 := eta_le_half p E
  have h3 := delta_pos E
  have h4 := delta_lt_one E
  unfold rate
  nlinarith [mul_pos h1 h3, mul_pos h1 (mul_pos h1 h3),
    mul_nonneg h1.le (mul_nonneg h1.le (sub_nonneg.mpr h4.le))]

theorem rate_lt_one {p E : ℝ} (hp : 0<p) (hs : 0<1-p) : rate p E<1 := by
  unfold rate
  exact sub_lt_self _ (mul_pos (pow_pos (eta_pos hp hs) 2) (delta_pos E))

/-- `eta p E` bounds the slope `weight (1-p) p u` away from 0 and 1 on `[-E, E]`. -/
theorem eta_bounds {p E : ℝ} (hp : 0<p) (hs : 0<1-p) {u : ℝ} (hu : u∈Icc (-E) E) :
    eta p E≤weight (1-p) p u ∧ eta p E≤1-weight (1-p) p u := by
  have hD : 0<(1-p)+p*Real.exp E := by positivity
  have hden : 0<(1-p)+p*Real.exp u := by positivity
  have leD : (1-p)+p*Real.exp u ≤ (1-p)+p*Real.exp E := by gcongr; exact hu.2
  have numerator : p*Real.exp (-E) ≤ p*Real.exp u := by gcongr; exact hu.1
  have η1 : eta p E ≤ p*Real.exp (-E)/((1-p)+p*Real.exp E) :=
    (min_le_right ..).trans (min_le_left ..)
  have η2 : eta p E ≤ (1-p)/((1-p)+p*Real.exp E) := (min_le_right ..).trans (min_le_right ..)
  constructor
  · exact η1.trans (div_le_div₀ (by positivity) numerator hden leD)
  · have id : 1-weight (1-p) p u = (1-p)/((1-p)+p*Real.exp u) := by
      unfold weight; field_simp; ring
    rw [id]
    exact η2.trans (div_le_div_of_nonneg_left hs.le hden leD)

/-- A good step (modified height at least `exp (-E₀/2)`) gains the factor
`rate p E₀` in two steps. -/
theorem two_step_gain {s p : ℝ} (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit s p t) (n : ℕ)
    (hh : Real.exp (-(energy (lr t 0) (lr t 1))/2) ≤ height s t n) :
    energy (lr t (n+2)) (lr t (n+3)) ≤
      rate p (energy (lr t 0) (lr t 1))*energy (lr t n) (lr t (n+1)) := by
  let R := lr t
  let e := fun n => energy (R n) (R (n+1))
  change e (n+2) ≤ rate p (e 0)*e n
  have hm : Antitone e := energy_monotone hp hs hs0 ht h
  have hE := energy_nonneg (R 0) (R (0+1))
  have hx (i : ℕ) : |R i| ≤ e 0 := (first_le ..).trans (hm (Nat.zero_le i))
  let η := eta p (e 0)
  let H := Real.exp (-(e 0)/2)
  let M := Real.exp (e 0)
  let δ := delta (e 0)
  let κ := η*δ
  have hη : 0<η := eta_pos hp hs
  have hη' : η≤1/2 := eta_le_half ..
  have hH : 0<H := Real.exp_pos _
  have hM : 0<M := Real.exp_pos _
  have hδ : 0<δ := delta_pos _
  have hδ' : δ<1 := delta_lt_one _
  have hκ : 0<κ := mul_pos hη hδ
  have hκ' : κ≤1 := by dsimp [κ]; nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hδ'.le)]
  have hq : rate p (e 0) = 1-η*κ := by dsimp only [rate,η,κ,δ]; ring
  have uBounds (n : ℕ) {u : ℝ}
      (hu : u∈Icc (min (R n) (R (n+1))) (max (R n) (R (n+1)))) :
      η≤weight (1-p) p u ∧ η≤1-weight (1-p) p u :=
    eta_bounds hp hs ⟨(le_min (abs_le.mp (hx n)).1 (abs_le.mp (hx (n+1))).1).trans hu.1,
      hu.2.trans (max_le (abs_le.mp (hx n)).2 (abs_le.mp (hx (n+1))).2)⟩
  obtain ⟨u,hu,v,hv,hz⟩ := step_weights hp hs hs0 ht h n
  let α := weight (1-p) p u
  let l := weight (height s t n) 1 v
  have ha := uBounds n hu
  have hl0 : 0<l := (weight_range (height_pos hs0 ht n) (by norm_num) v).1
  have hl1 : l<1 := (weight_range (height_pos hs0 ht n) (by norm_num) v).2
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
  obtain ⟨u',hu',v',_,hv'⟩ := step_weights hp hs hs0 ht h (n+1)
  have hb := uBounds (n+1) hu'
  have hl' := weight_range (height_pos hs0 ht (n+1)) (by norm_num : (0:ℝ)<1) v'
  have hvv := Case99Parity.Estimates.propagate_reduced_coordinate
    (second_le (R n) (R (n+1))) bound
    ((diff_le (R (n+1)) (R (n+2))).trans (hm (Nat.le_succ n)))
    hη.le hκ.le hκ' hb.1 hb.2 hl'.1.le hl'.2.le
  change R (n+3) = _ at hv'
  dsimp only at hvv
  rw [hq]
  apply energy_le
  · refine bound.trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg ..))
    nlinarith [mul_nonneg (show 0≤1-η by linarith) hκ.le]
  · rw [hv']; exact hvv.1
  · rw [hv']; exact hvv.2

/-- Three-step contraction with its explicit constant:
`E (n+3) ≤ rate p (E 0) * E n` for all `n`. -/
theorem triple_decay {s p : ℝ} (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s)
    {t : ℕ → ℝ} (ht : ∀ n, 0<t n) (h : Orbit s p t) (n : ℕ) :
    energy (lr t (n+3)) (lr t (n+4)) ≤
      rate p (energy (lr t 0) (lr t 1))*energy (lr t n) (lr t (n+1)) := by
  let e := fun n => energy (lr t n) (lr t (n+1))
  have hm : Antitone e := energy_monotone hp hs hs0 ht h
  have hx : |lr t n| ≤ e 0 := (first_le ..).trans (hm (Nat.zero_le n))
  have hq := rate_pos (E:=e 0) hp hs
  rcases height_pair hs0 ht n (e 0) hx with hf|hl
  · exact (hm (show n+2≤n+3 by omega)).trans (two_step_gain hp hs hs0 ht h n hf)
  · exact (two_step_gain hp hs hs0 ht h (n+1) hl).trans
      (mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) hq.le)

/-- Geometric decay with explicit constants: if `e ≥ 0` is non-increasing and
`e (n+3) ≤ q e n` with `0 < q < 1`, then `e n ≤ (e 0 / r^2) * r^n` with `r = q^(1/3)`. -/
theorem geometric_explicit {e : ℕ → ℝ} (he : ∀ n, 0≤e n) (hm : Antitone e)
    {q : ℝ} (hq : 0<q) (hq' : q<1) (hd : ∀ n, e (n+3)≤q*e n) (n : ℕ) :
    0 < q ^ ((3:ℝ)⁻¹) ∧ q ^ ((3:ℝ)⁻¹) < 1 ∧
    e n ≤ e 0/(q ^ ((3:ℝ)⁻¹))^2*(q ^ ((3:ℝ)⁻¹))^n := by
  set r := q ^ ((3:ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos hq _
  have hr' : r<1 := Real.rpow_lt_one hq.le hq' (by norm_num)
  have hr3 : r^3=q := Real.rpow_inv_natCast_pow (n:=3) hq.le (by decide)
  set A := e 0/r^2
  have hA : 0≤A := div_nonneg (he 0) (sq_nonneg _)
  have heq : A*r^2=e 0 := div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
  refine ⟨hr, hr', ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h3 : n<3
    · exact (hm (Nat.zero_le n)).trans (heq ▸ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr'.le (by omega : n≤2)) hA)
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
      calc e (m+3) ≤ q*e m := hd m
           _ ≤ q*(A*r^m) := mul_le_mul_of_nonneg_left (ih m (by omega)) hq.le
           _ = A*r^(m+3) := by rw [pow_add,hr3]; ring

/-- Block bound `e (3 * m + j) ≤ q ^ m * e 0` for `j ∈ {0, 1, 2}` and explicit
partial-sum bound `∑ i ∈ Finset.range N, |X i| ≤ 3 * e 0 / (1 - q)`. -/
theorem sum_range_le_three_div {X e : ℕ → ℝ} {q : ℝ}
    (hXe : ∀ n, |X n| ≤ e n) (he0 : 0 ≤ e 0) (hm : Antitone e)
    (hq0 : 0 < q) (hq1 : q < 1) (hd : ∀ n, e (n + 3) ≤ q * e n) (N : ℕ) :
    ∑ i ∈ Finset.range N, |X i| ≤ 3 * e 0 / (1 - q) := by
  have hblock (m j : ℕ) : e (3 * m + j) ≤ q ^ m * e 0 := by
    induction m with
    | zero => simpa using hm (Nat.zero_le j)
    | succ m ih =>
      calc e (3 * (m + 1) + j) = e ((3 * m + j) + 3) := by ring_nf
        _ ≤ q * e (3 * m + j) := hd (3 * m + j)
        _ ≤ q * (q ^ m * e 0) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (m + 1) * e 0 := by rw [pow_succ']; ring
  have htriple (M : ℕ) : ∑ i ∈ Finset.range (3 * M), |X i| ≤
      ∑ m ∈ Finset.range M, 3 * e 0 * q ^ m := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have b0 : |X (3 * M)| ≤ q ^ M * e 0 := (hXe _).trans (by simpa using hblock M 0)
      have b1 : |X (3 * M + 1)| ≤ q ^ M * e 0 := (hXe _).trans (hblock M 1)
      have b2 : |X (3 * M + 1 + 1)| ≤ q ^ M * e 0 :=
        (hXe _).trans (by simpa [Nat.add_assoc] using hblock M 2)
      linarith
  have hgeom (M : ℕ) : ∑ m ∈ Finset.range M, 3 * e 0 * q ^ m ≤ 3 * e 0 / (1 - q) := by
    rw [← Finset.mul_sum, geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hqm : 0 ≤ q ^ M := pow_nonneg hq0.le M
    have hfrac : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
      field_simp [hne, h1q.ne']
      ring
    rw [hfrac]
    calc 3 * e 0 * ((1 - q ^ M) / (1 - q))
        ≤ 3 * e 0 * (1 / (1 - q)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) h1q.le
      _ = 3 * e 0 / (1 - q) := by ring
  calc ∑ i ∈ Finset.range N, |X i|
      ≤ ∑ i ∈ Finset.range (3 * N), |X i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ m ∈ Finset.range N, 3 * e 0 * q ^ m := htriple N
    _ ≤ 3 * e 0 / (1 - q) := hgeom N

/-- The two parities converge to positive limits `u`, `v` with `u*v = s+u+v`. -/
theorem parity_limits {s p : ℝ} (hp : 0<p) (hs : 0<1-p) (hs0 : 0≤s) {t : ℕ → ℝ}
    (ht : ∀ n, 0<t n) (h : Orbit s p t) :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ Tendsto (fun k => t (2*k)) atTop (𝓝 u) ∧
      Tendsto (fun k => t (2*k+1)) atTop (𝓝 v) ∧ u*v=s+u+v := by
  obtain ⟨A,r,hA,hr,hr',hgeom⟩ := geometric (fun _ => energy_nonneg ..)
    (energy_monotone hp hs hs0 ht h) (rate_pos hp hs) (rate_lt_one hp hs)
    (fun n => triple_decay hp hs hs0 ht h n)
  have limit (j : ℕ) : ∃ v:ℝ, 0<v ∧ Tendsto (fun k => t (2*k+j)) atTop (𝓝 v) := by
    let σ := fun k : ℕ => Real.log (t (2*k+j))
    have hc : CauchySeq σ := by
      apply cauchySeq_of_le_geometric r A hr'
      intro k
      have eq : dist (σ k) (σ (k+1)) = |lr t (2*k+j)| := by
        unfold σ lr
        rw [Real.dist_eq,Real.log_div (ht _).ne' (ht _).ne',abs_sub_comm]
        rw [show 2*(k+1)+j=2*k+j+2 by omega]
      rw [eq]
      exact (first_le ..).trans ((hgeom (2*k+j)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr'.le (by omega : k≤2*k+j)) hA))
    obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨Real.exp L,Real.exp_pos _,?_⟩
    simpa (disch := exact ht _) only [Function.comp_def,σ,Real.exp_log] using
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
  have hrec (k : ℕ) : t (2*k+3)*(p*t (2*k+2)+(1-p)*t (2*k))=s+t (2*k)+t (2*k+1) :=
    (eq_div_iff (den _).ne').mp (h _)
  have hlim := ho'.mul ((he'.const_mul p).add (he.const_mul (1-p)))
  have heq := tendsto_nhds_unique (hlim.congr (fun k => hrec k))
    ((tendsto_const_nhds.add he).add ho)
  linear_combination heq

/-- Normalization in four/five coefficients: if `γ = δ` then `t = ((B+D)/δ) x`
solves the normalized recurrence with `p = B/(B+D)` and `s = α(B+D)/δ²`. -/
theorem orbit_of_four_coefficients {α δ B D : ℝ} (hδ : 0<δ) (hB : 0<B) (hD : 0<D)
    {x : ℕ → ℝ} (hx : ∀ n, 0<x n)
    (orb : ∀ n, x (n+3)=(α+δ*x (n+1)+δ*x n)/(B*x (n+2)+D*x n)) :
    Orbit (α*(B+D)/δ^2) (B/(B+D)) (fun n => (B+D)/δ*x n) := by
  intro n
  have hBD : 0<B+D := by linarith
  have hd : 0<B*x (n+2)+D*x n := add_pos (mul_pos hB (hx _)) (mul_pos hD (hx _))
  have hs' : 1-B/(B+D)=D/(B+D) := by field_simp; ring
  show (B+D)/δ*x (n+3) = (α*(B+D)/δ^2+(B+D)/δ*x n+(B+D)/δ*x (n+1)) /
    (B/(B+D)*((B+D)/δ*x (n+2))+(1-B/(B+D))*((B+D)/δ*x n))
  rw [hs', orb n]
  field_simp
  ring

/-- The equation in original coefficients at the critical value `γ = δ`:
for `α ≥ 0` and `δ, B, D > 0`, every positive solution has positive parity
limits `U`, `V` with `(B+D) U V = α + δ (U+V)`. -/
theorem critical_limits {α δ B D : ℝ} (hα : 0≤α) (hδ : 0<δ) (hB : 0<B) (hD : 0<D)
    {x : ℕ → ℝ} (h0 : 0<x 0) (h1 : 0<x 1) (h2 : 0<x 2)
    (orb : ∀ n, x (n+3)=(α+δ*x (n+1)+δ*x n)/(B*x (n+2)+D*x n)) :
    ∃ U V : ℝ, 0<U ∧ 0<V ∧ Tendsto (fun k => x (2*k)) atTop (𝓝 U) ∧
      Tendsto (fun k => x (2*k+1)) atTop (𝓝 V) ∧ (B+D)*U*V=α+δ*(U+V) := by
  have hx (n : ℕ) : 0<x n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | n+3 =>
        rw [orb]
        exact div_pos (add_pos_of_nonneg_of_pos
            (add_nonneg hα (mul_pos hδ (ih _ (by omega))).le) (mul_pos hδ (ih _ (by omega))))
          (add_pos (mul_pos hB (ih _ (by omega))) (mul_pos hD (ih _ (by omega))))
  have hBD : 0<B+D := by linarith
  let c := (B+D)/δ
  let p := B/(B+D)
  let s := α*(B+D)/δ^2
  let t := fun n => c*x n
  have hc : 0<c := div_pos hBD hδ
  have hp : 0<p := div_pos hB hBD
  have hs' : 1-p=D/(B+D) := by dsimp [p]; field_simp; ring
  have hs : 0<1-p := hs' ▸ div_pos hD hBD
  have hs0 : 0≤s := by dsimp [s]; positivity
  have ht (n : ℕ) : 0<t n := mul_pos hc (hx n)
  have horb : Orbit s p t := orbit_of_four_coefficients hδ hB hD hx orb
  obtain ⟨u,v,hu,hv,he,ho,hrel⟩ := parity_limits hp hs hs0 ht horb
  have cancel (n : ℕ) : t n/c=x n := by dsimp [t]; field_simp
  refine ⟨u/c,v/c,div_pos hu hc,div_pos hv hc,
    (he.div_const c).congr (fun k => cancel _),(ho.div_const c).congr (fun k => cancel _),?_⟩
  have e : (B+D)*(u/c)*(v/c)-(α+δ*(u/c+v/c)) = δ^2/(B+D)*(u*v-(s+u+v)) := by
    dsimp only [c,s]
    field_simp
    ring
  have z : u*v-(s+u+v) = 0 := sub_eq_zero.mpr hrel
  rw [z, mul_zero] at e
  exact sub_eq_zero.mp e

end Case181Parity

/-! ## Auxiliary orbit lemmas for `Statement.lean` -/

namespace Case181Aux

theorem pos_of_rec {α γ δ B D : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) (hδ : 0 < δ) (hB : 0 < B)
    (hD : 0 < D) {x : ℕ → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∀ n : ℕ, 0 < x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | n + 3 =>
      rw [hrec]
      exact div_pos
        (add_pos_of_nonneg_of_pos (add_nonneg hα (mul_pos hγ (ih _ (by omega))).le)
          (mul_pos hδ (ih _ (by omega))))
        (add_pos (mul_pos hB (ih _ (by omega))) (mul_pos hD (ih _ (by omega))))

theorem pos_of_rec_one {α B : ℝ} (hα : 0 ≤ α) (hB : 0 < B)
    {x : ℕ → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∀ n : ℕ, 0 < x n :=
  pos_of_rec hα one_pos one_pos hB one_pos h0 h1 h2 (fun n => by simpa using hrec n)

theorem tendsto_zero_of_parities {f : ℕ → ℝ}
    (he : Tendsto (fun k : ℕ => f (2 * k)) atTop (𝓝 0))
    (ho : Tendsto (fun k : ℕ => f (2 * k + 1)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := he ε hε
  obtain ⟨N2, hN2⟩ := ho ε hε
  refine ⟨2 * (N1 + N2) + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

theorem bounds_of_parity_limits {x : ℕ → ℝ} {U V : ℝ} (hx : ∀ n, 0 < x n)
    (hU : 0 < U) (hV : 0 < V)
    (he : Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U))
    (ho : Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ x n ∧ x n ≤ M := by
  have le := (Real.continuousAt_log hU.ne').tendsto.comp he
  have lo := (Real.continuousAt_log hV.ne').tendsto.comp ho
  obtain ⟨a1, ha1⟩ := le.bddBelow_range
  obtain ⟨a2, ha2⟩ := lo.bddBelow_range
  obtain ⟨b1, hb1⟩ := le.bddAbove_range
  obtain ⟨b2, hb2⟩ := lo.bddAbove_range
  refine ⟨Real.exp (min a1 a2), Real.exp (max b1 b2), Real.exp_pos _, fun n => ?_⟩
  have key : min a1 a2 ≤ Real.log (x n) ∧ Real.log (x n) ≤ max b1 b2 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨(min_le_left _ _).trans (ha1 ⟨k, rfl⟩), (hb1 ⟨k, rfl⟩).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans (ha2 ⟨k, rfl⟩), (hb2 ⟨k, rfl⟩).trans (le_max_right _ _)⟩
  constructor
  · have := Real.exp_le_exp.mpr key.1
    rwa [Real.exp_log (hx n)] at this
  · have := Real.exp_le_exp.mpr key.2
    rwa [Real.exp_log (hx n)] at this

theorem normalized_orbit {α B : ℝ} (hB : 0 < B) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    Case181Parity.Orbit ((1 + B) * α) (B / (1 + B)) (fun n => (1 + B) * x n) := by
  intro n
  have hc : 0 < 1 + B := by linarith
  have hd : 0 < B * x (n + 2) + x n := add_pos (mul_pos hB (hx _)) (hx _)
  have hs' : 1 - B / (1 + B) = 1 / (1 + B) := by field_simp; ring
  dsimp only
  rw [hs', hrec n]
  field_simp
  ring

theorem normalize_case99 {γ δ B D : ℝ} (hδ : 0 < δ) (hD : 0 < D) {x : ℕ → ℝ}
    (hrec : ∀ n : ℕ, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∀ n : ℕ, D / δ * x (n + 3) =
      (γ / δ * (D / δ * x (n + 1)) + D / δ * x n) /
        (B / D * (D / δ * x (n + 2)) + D / δ * x n) := by
  intro n
  rw [hrec n]
  have den : B / D * (D / δ * x (n + 2)) + D / δ * x n = (B * x (n + 2) + D * x n) / δ := by
    field_simp
  rw [den, div_div_eq_mul_div]
  by_cases hz : B * x (n + 2) + D * x n = 0
  · simp [hz]
  · field_simp

def solution (α B a b c : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | n + 3 => (α + solution α B a b c (n + 1) + solution α B a b c n) /
      (B * solution α B a b c (n + 2) + solution α B a b c n)

/-- Telescoping logarithmic parity deviations bounded by finite partial sums of `|X n|`. -/
theorem abs_log_parities_le_sum {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (K : ℕ) :
    let X : ℕ → ℝ := fun n => Real.log (x (n + 2) / x n)
    |Real.log (x (2 * K) / x 0)| + |Real.log (x (2 * K + 1) / x 1)| ≤
      ∑ n ∈ Finset.range (2 * K), |X n| := by
  intro X
  have tel (j K : ℕ) : Real.log (x (2 * K + j) / x j) =
      ∑ k ∈ Finset.range K, X (2 * k + j) := by
    induction K with
    | zero =>
      simp [(hx j).ne']
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      dsimp [X]
      rw [Real.log_div (hx _).ne' (hx _).ne',
        Real.log_div (hx _).ne' (hx _).ne',
        Real.log_div (hx _).ne' (hx _).ne']
      rw [show 2 * (K + 1) + j = 2 * K + j + 2 by omega]
      ring
  have split_sum (K : ℕ) :
      (∑ k ∈ Finset.range K, |X (2 * k)|) + (∑ k ∈ Finset.range K, |X (2 * k + 1)|) =
        ∑ n ∈ Finset.range (2 * K), |X n| := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      linarith
  have h0 := tel 0 K
  simp only [Nat.add_zero] at h0
  have h1 := tel 1 K
  calc |Real.log (x (2 * K) / x 0)| + |Real.log (x (2 * K + 1) / x 1)|
      = |∑ k ∈ Finset.range K, X (2 * k)| + |∑ k ∈ Finset.range K, X (2 * k + 1)| := by
        rw [h0, h1]
    _ ≤ (∑ k ∈ Finset.range K, |X (2 * k)|) + (∑ k ∈ Finset.range K, |X (2 * k + 1)|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ n ∈ Finset.range (2 * K), |X n| := split_sum K

end Case181Aux
