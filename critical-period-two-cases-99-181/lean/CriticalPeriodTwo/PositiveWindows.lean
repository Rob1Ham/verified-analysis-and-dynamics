import CriticalPeriodTwo.PositiveBounds

noncomputable section
open Filter Topology
namespace PositiveBounds

/-- Once two successive low terms are at least w, their replacements
admit a uniform lower bound on any run H≥R. -/
theorem improvement {b g R w a h z : ℝ} (hb : 0<b) (hg : 0<g) (hR : 0<R)
    (hw : 0<w) (ha : w≤a) (hz : w≤z) (hH : R≤h) :
    (b+1)*w/(b*g+(1+b/R)*((b+1)*w)) ≤ step b g h z (step b g a h z) := by
  let D := b*z+a
  have h0 : 0<h := hR.trans_le hH
  have ha0 : 0<a := hw.trans_le ha
  have hz0 : 0<z := hw.trans_le hz
  have hd : 0<D := add_pos (mul_pos hb hz0) ha0
  have hs : 0<step b g a h z := div_pos (add_pos (mul_pos hg h0) ha0) hd
  have htt : 0<1+b/R := by positivity
  have hD : (b+1)*w≤D := by dsimp [D];nlinarith only [ha,mul_le_mul_of_nonneg_left hz hb.le]
  have hsmall : a/h≤D/R := by
    apply (div_le_div_iff₀ h0 hR).2
    have hA : a≤D := by dsimp [D]; linarith [mul_pos hb hz0]
    exact mul_le_mul hA hH hR.le hd.le
  calc
    _ ≤ D/(b*g+(1+b/R)*D) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hb.le hg.le)]
    _ ≤ D/(b*g+D+b*(a/h)) := by
      apply div_le_div_of_nonneg_left hd.le (by positivity)
      have hin := mul_le_mul_of_nonneg_left hsmall hb.le
      nlinarith only [hin,show b*(D/R)=b/R*D by ring]
    _ = h/(b*(step b g a h z)+h) := by
      unfold step;change _=h/(b*((g*h+a)/D)+h)
      have hden : 0<b*((g*h+a)/D)+h := by positivity
      field_simp [hd.ne',h0.ne',hden.ne'];ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_pos hg hz0]

theorem finite_warmup {b g R θ m : ℝ} (hb : 0<b) (hg : 0<g) (hR : 0<R)
    (ht : 0<θ) (hm : 0<m) (hmθ : m≤θ)
    (gap : b*g+(1+b/R)*((b+1)*θ)<b+1)
    {l H : ℕ → ℝ} (hl : ∀ n,m≤l n)
    (hH : ∀ n,H (n+1)=step b g (l n) (H n) (l (n+1)))
    (hL : ∀ n,l (n+2)=step b g (H n) (l (n+1)) (H (n+1))) :
    ∃ J : ℕ, ∀ s : ℕ, (∀ i≤2*J, R≤H (s+i)) →
       θ≤l (s+2*J) ∧ θ≤l (s+2*J+1) := by
  let D := b*g+(1+b/R)*((b+1)*θ)
  have hD : 0<D := by dsimp [D]; positivity
  let f := (b+1)/D
  have hF : 1<f := (one_lt_div hD).2 gap
  have powlim := tendsto_pow_atTop_atTop_of_one_lt hF
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (powlim.eventually_ge_atTop (θ/m))
  refine ⟨J,?_⟩
  intro s high
  let w := fun j : ℕ => min θ (f^j*m)
  have hw (j : ℕ) : 0<w j := lt_min ht (mul_pos (pow_pos (by linarith : 0<f) j) hm)
  have hwt (j : ℕ) : w j≤θ := min_le_left ..
  have nxt (j : ℕ) : w (j+1)≤f*w j := by
    rcases le_total θ (f^j*m) with hh|hh
    · rw [show w j=θ from min_eq_left hh]
      exact (hwt _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hF.le ht.le])
    · rw [show w j=f^j*m from min_eq_right hh]
      have h := min_le_right θ (f^(j+1)*m)
      unfold w; rw [pow_succ] at h ⊢; convert h using 1; ring
  have rise {i j : ℕ} (ha : w j≤l i) (hz : w j≤l (i+1)) (hR' : R≤H i) :
      f*w j ≤ l (i+2) := by
    rw [hL i,hH i]
    apply le_trans _ (improvement hb hg hR (hw j) ha hz hR')
    have hs : 0<b*g+(1+b/R)*((b+1)*w j) := by positivity [hw j]
    have hd : b*g+(1+b/R)*((b+1)*w j)≤D := by
      dsimp [D];gcongr;exact hwt j
    calc f*w j = ((b+1)*w j)/D := by dsimp [f];ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity [hw j]) hs hd
  have at_pair (j : ℕ) (hj : j≤J) : w j≤l (s+2*j) ∧ w j≤l (s+2*j+1) := by
    induction j with
    | zero => simpa [w,min_eq_right hmθ] using And.intro (hl s) (hl (s+1))
    | succ j ih =>
      obtain ⟨ha,hz⟩ := ih (by omega)
      have first := rise ha hz (high (2*j) (by omega))
      have keep : w j ≤ f*w j := by nlinarith only [mul_le_mul_of_nonneg_right hF.le (hw j).le]
      have hh := high (2*j+1) (by omega)
      rw [← Nat.add_assoc] at hh
      have second := rise hz (keep.trans first) hh
      constructor
      · simpa only [Nat.mul_succ,Nat.add_assoc] using (nxt j).trans first
      · simpa only [Nat.mul_succ,Nat.add_assoc] using (nxt j).trans second
  have hj : θ≤f^J*m := (div_le_iff₀ hm).1 (hJ J le_rfl)
  simpa [w,min_eq_left hj] using at_pair J le_rfl

end PositiveBounds
