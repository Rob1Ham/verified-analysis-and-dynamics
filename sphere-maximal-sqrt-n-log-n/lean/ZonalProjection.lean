/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ZonalSeries
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace Real CapCoordinates ConeSurface
open scoped NNReal ENNReal Topology
namespace SphereZonal
open SpherePoisson SphericalHarmonics SphereExtension

/-- Testing a kernel at a given pole against a continuous function is bounded in the
uniform norm on the entire sphere product. -/
def moment {m : ℕ} (x : Surface m) (f : SpaceC m) : KernelSpace (m+1) →L[ℝ] ℝ :=
  total.comp ((inclusion m).comp
    (((ContinuousLinearMap.mul ℝ (SpaceC m)) f).comp
      (ContinuousMap.compCLM ℝ ℝ (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩:
        C(Surface m, Surface m × Surface m)))))

theorem moment_integral {m : ℕ} (x : Surface m) (f : SpaceC m) (K : KernelSpace (m+1)) :
    moment x f K = ∫ y, K (x,y)*f y ∂μ (m+1) := by
  unfold moment
  simp only [ContinuousLinearMap.comp_apply, inclusion_total]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

private def monomial (k : ℕ) (c : ℝ) := FormalMultilinearSeries.ofScalars ℝ (fun j => if j=k then c else 0)

private theorem monomial_series (k : ℕ) (c : ℝ) :
    HasFPowerSeriesAt (fun r : ℝ => r^k*c) (monomial k c) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  apply Eventually.of_forall
  intro r
  simp only [monomial,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add,mul_ite,mul_zero]
  have h := hasSum_single (f:=fun n : ℕ => if n=k then r^n*c else 0) k (fun j hj => ite_eq_right hj)
  simpa using h

private theorem moment_series {n : ℕ} (hn : 2 ≤ n) (L : KernelSpace n →L[ℝ] ℝ) :
    HasFPowerSeriesAt (fun r => L (generating n r)) (L.compFormalMultilinearSeries (series hn)) 0 := by
  obtain ⟨R, h⟩ := series_represents hn
  exact ⟨R,L.comp_hasFPowerSeriesOnBall h⟩

/-- The kth coefficient of the genuine Poisson kernel projects a harmonic trace
of degree l to itself for k=l and to zero otherwise. -/
theorem zonal_reproduces {m : ℕ} (hm : 1 ≤ m) (k l : ℕ) {h : E (m+1) → ℝ}
    (hh : HarmonicOnNhd h (ball 0 1))
    (hom : ∀ (r : ℝ) (x : E (m+1)), 0 ≤ r → h (r • x) = r^l*h x) (x : Surface m) :
    (∫ y : Surface m, zonal (show 2≤m+1 by omega) k (x,y)*h y ∂μ (m+1)) =
      if k=l then h x else 0 := by
  have hn : 2 ≤ m+1 := by omega
  have hc := (harmonic_from_ball l hh hom).continuousOn
  let f : SpaceC m := ⟨fun y => h y, (continuousOn_univ.mp hc).comp continuous_subtype_val⟩
  let L := moment x f
  have ms := moment_series hn L
  have ps := monomial_series l (h x)
  have onRight : ∀ᶠ r : ℝ in 𝓝[>] 0, L (generating (m+1) r) = r^l*h x := by
    filter_upwards [(generating_geometric hn).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r geom ro rp
    rw [show L (generating (m+1) r) = ∫ y, kernel r x y * h y ∂μ (m+1) by
      simp only [L,moment_integral,geom];rfl]
    exact homogeneous_poisson hn l (hc.mono (subset_univ _)) hh hom ⟨le_of_lt rp,ro⟩ x
  have onBoth := (ms.analyticAt.frequently_eq_iff_eventually_eq ps.analyticAt).mp
    (onRight.frequently.filter_mono (nhdsWithin_mono 0 (fun y (hy : 0<y) => ne_of_gt hy)))
  have coeff := congrArg (fun P : FormalMultilinearSeries ℝ ℝ ℝ => P.coeff k)
    (ms.eq_formalMultilinearSeries_of_eventually ps onBoth)
  change L (zonal hn k) = (monomial l (h x)).coeff k at coeff
  simp only [monomial,FormalMultilinearSeries.coeff_ofScalars] at coeff
  simpa only [L,moment_integral,f,ContinuousMap.coe_mk] using coeff

/-- Symmetry of every coefficient follows from symmetry of the geometric kernel. -/
theorem zonal_symmetric {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x y : S n) :
    zonal hn k (x,y) = zonal hn k (y,x) := by
  let L := ContinuousMap.evalCLM ℝ (M:=ℝ) (x,y)
  let R := ContinuousMap.evalCLM ℝ (M:=ℝ) (y,x)
  have eq : ∀ᶠ r in 𝓝 (0:ℝ), L (generating n r)=R (generating n r) := by
    filter_upwards [generating_geometric hn] with r h
    exact (h x y).trans ((symmetry r x y).trans (h y x).symm)
  exact congrArg (fun P : FormalMultilinearSeries ℝ ℝ ℝ => P.coeff k)
    ((moment_series hn L).eq_formalMultilinearSeries_of_eventually (moment_series hn R) eq)

end SphereZonal
