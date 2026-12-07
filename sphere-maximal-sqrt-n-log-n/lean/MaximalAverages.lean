/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import AngularCaps
import PoissonAverages

noncomputable section
open scoped ENNReal
open Set MeasureTheory Metric Real Filter
open SphericalCapBounds ConeSurface CapCoordinates
namespace SpherePoisson

def intrinsicMaximal {n:ℕ} (x:S n) (f:S n→ℝ):ℝ≥0∞ :=
  ⨆ θ:{θ:ℝ // θ∈Ioc 0 Real.pi}, ENNReal.ofReal
    ((∫y in AngularCaps.ball x θ, f y ∂μ n)/(μ n).real (AngularCaps.ball x θ))

def middleSup {n:ℕ} (x:S n) (f:S n→ℝ):ℝ≥0∞ :=
  ⨆ t:{t:ℝ // 1/Real.sqrt (n:ℝ)≤t ∧ t≤Real.sqrt (2*(1-1/(n:ℝ)))},
    ENNReal.ofReal ((Real.sqrt (shape n t)/t)*extension f (middleRadius t) x)

def smallSup {n:ℕ} (x:S n) (f:S n→ℝ):ℝ≥0∞ :=
  ⨆ t:{t:ℝ // 0<t ∧ t≤1/Real.sqrt (n:ℝ)}, ENNReal.ofReal (extension f (smallRadius n t) x)

theorem maximal_1_4 :
    ∃C:ℝ,0<C ∧ ∀(n:ℕ) (_:2≤n) (x:S n) (f:S n→ℂ),Integrable f (μ n) →
      let g:=fun y=>‖f y‖
      intrinsicMaximal x g ≤ ENNReal.ofReal C *
        max (max (middleSup x g) ((n:ℝ≥0∞)*smallSup x g)) (ENNReal.ofReal (extension g (1/(n:ℝ)) x)) := by
  obtain ⟨C,cp,all⟩:=li_1_4
  refine ⟨C,cp,?_⟩
  intro n hn x f fi g
  apply iSup_le
  intro θ
  let t:=2*Real.sin (θ.val/2)
  have ⟨tp,hi⟩:=AngularCaps.radii θ.property
  have ae:=AngularCaps.closed_ae hn x θ.property
  have equal:(μ n).real (AngularCaps.ball x θ)=(μ n).real (ClosedCaps.closed x t):=
    congrArg ENNReal.toReal (measure_congr ae)
  rw [setIntegral_congr_set ae,equal]
  have h:=all n hn x g fi.norm (Eventually.of_forall fun y=>norm_nonneg _) t tp hi
  let M:=max (max (middleSup x g) ((n:ℝ≥0∞)*smallSup x g)) (ENNReal.ofReal (extension g (1/(n:ℝ)) x))
  change ENNReal.ofReal _≤ENNReal.ofReal C*M
  by_cases small:t≤1/Real.sqrt (n:ℝ)
  · apply (ENNReal.ofReal_le_ofReal (h.1 small)).trans
    rw [mul_assoc,ENNReal.ofReal_mul cp.le,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    apply mul_le_mul_right
    have below:ENNReal.ofReal (extension g (smallRadius n t) x)≤smallSup x g:=
      le_iSup (fun u:{u:ℝ // 0<u ∧ u≤1/Real.sqrt (n:ℝ)}=>ENNReal.ofReal (extension g (smallRadius n u) x)) ⟨t,tp,small⟩
    exact (mul_le_mul_right below (n:ℝ≥0∞)).trans ((le_max_right _ _).trans (le_max_left _ _))
  by_cases middle:t≤Real.sqrt (2*(1-1/(n:ℝ)))
  · apply (ENNReal.ofReal_le_ofReal (h.2.1 (le_of_not_ge small) middle)).trans
    rw [mul_assoc,ENNReal.ofReal_mul cp.le]
    apply mul_le_mul_right
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    exact le_iSup_of_le (⟨t,le_of_not_ge small,middle⟩:{u:ℝ // 1/Real.sqrt (n:ℝ)≤u ∧ u≤Real.sqrt (2*(1-1/(n:ℝ)))}) le_rfl
  · apply (ENNReal.ofReal_le_ofReal (h.2.2 (le_of_not_ge middle))).trans
    rw [ENNReal.ofReal_mul cp.le]
    exact mul_le_mul_right (le_max_right _ _) _

end SpherePoisson
