import PoissonAverages

noncomputable section
open MeasureTheory Set Filter Topology
namespace PoissonAverages

def denominator (r t : ℝ) := 1 + r^2 - 2*r*Real.cos t
def weight (r t : ℝ) := (1-r^2) / denominator r t

theorem denominator_pos {r:ℝ} (hr:r∈Ico 0 1) (t:ℝ) : 0 < denominator r t := by
  have q : (1-r)^2 ≤ denominator r t := by
    unfold denominator
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (Real.cos_le_one t))]
  exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr.2)) q

theorem weight_nonneg {r:ℝ} (hr:r∈Ico 0 1) (t:ℝ) : 0≤weight r t :=
  div_nonneg (by nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])])
    (denominator_pos hr _).le

theorem denominator_deriv (r t:ℝ) : HasDerivAt (denominator r) (2*r*Real.sin t) t := by
  change HasDerivAt ((fun _ :ℝ=>1+r^2)-(fun y=>2*r*Real.cos y)) (2*r*Real.sin t) t
  convert (hasDerivAt_const t (1+r^2)).sub ((Real.hasDerivAt_cos t).const_mul (2*r)) using 1 <;> first | rfl | ring

theorem weight_deriv {r:ℝ} (hr:r∈Ico 0 1) (t:ℝ) :
    HasDerivAt (weight r) (-((1-r^2)*(2*r*Real.sin t)) / (denominator r t)^2) t := by
  change HasDerivAt ((fun _ :ℝ=>1-r^2)/denominator r) _ t
  simpa only [zero_mul,zero_sub] using (hasDerivAt_const t (1-r^2)).div (denominator_deriv r t) (denominator_pos hr t).ne'

theorem weight_ac {r:ℝ} (hr:r∈Ico 0 1) (δ:ℝ) : AbsolutelyContinuousOnInterval (weight r) 0 δ := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  change ContDiffOn ℝ 1 (fun t : ℝ => (1-r^2)/(1+r^2-2*r*Real.cos t)) _
  exact contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul Real.contDiff_cos.contDiffOn)) (fun t _ => (denominator_pos hr t).ne')

theorem weight_decreases {r δ:ℝ} (hr:r∈Ico 0 1) (hδ:δ≤Real.pi) (t:ℝ) (ht:t∈Icc 0 δ) :
    deriv (weight r) t≤0 := by
  rw [(weight_deriv hr t).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply neg_nonpos.mpr
  exact mul_nonneg (by nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])])
    (mul_nonneg (by linarith [hr.1]) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hδ)))

theorem weighted_local {r δ:ℝ} (hr:r∈Ico 0 1) (hd:δ∈Icc 0 Real.pi) {g:ℝ→ℝ}
    (hg:IntervalIntegrable g volume 0 δ) (integral_bound:∀s∈Icc 0 δ,(∫ x in 0..s,g x)≤0) :
    (∫ t in 0..δ,weight r t*g t)≤0 :=
  decreasing_weight hd.1 (weight_ac hr δ) (weight_nonneg hr _) (weight_decreases hr hd.2) hg integral_bound

end PoissonAverages
