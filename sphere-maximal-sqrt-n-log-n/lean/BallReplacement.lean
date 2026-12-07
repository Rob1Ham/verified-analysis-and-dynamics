/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonBoundary
import HarmonicSimilarity
import Mathlib.Topology.Piecewise
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology Classical
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def pole (a : E) (R : ℝ) (θ : Dir E) := a+R • (θ:E)

theorem pole_mem {R : ℝ} (rp : 0<R) (a : E) (θ : Dir E) : pole a R θ∈sphere a R := by
  simp [pole,Metric.mem_sphere,dist_eq_norm,norm_smul,abs_of_pos rp,mem_sphere_zero_iff_norm.mp θ.2]

def extendBall (a : E) (R : ℝ) (g : Dir E → ℝ) (x : E) :=
  extension g (similarity a R⁻¹ x)

theorem extendBall_harmonic {R : ℝ} (rp : 0<R) (a : E) {g : Dir E → ℝ}
    (integrable : Integrable g (surface E)) (pos : 0≤g) :
    HarmonicOnNhd (extendBall a R g) (ball a R) := by
  have h := similarity_harmonic a R⁻¹ isOpen_ball (harmonic_extension_nonnegative integrable pos)
  exact h.mono (fun x hx => (scale_ball rp a x).mpr hx)

theorem extendBall_boundary {R : ℝ} (rp : 0<R) (a : E) (g : Dir E → ℝ) (gc : Continuous g)
    (bounds : ∀ θ,g θ∈Icc 0 1) {z : E} (hz : z∈sphere a R) : ∃ θ : Dir E,
    pole a R θ=z ∧ Tendsto (extendBall a R g) (𝓝[ball a R] z) (𝓝 (g θ)) := by
  let T := similarity a R⁻¹
  have Z : ‖z-a‖=R := by simpa [mem_sphere,dist_eq_norm] using hz
  have tnorm : ‖T z‖=1 := by
    simp [T,similarity,norm_smul,abs_of_pos rp,Z,rp.ne']
  let θ : Dir E := ⟨T z,mem_sphere_zero_iff_norm.mpr tnorm⟩
  have poleEq : pole a R θ=z := by
    dsimp [pole,θ,T,similarity]
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    abel
  have Tcont : Continuous T := continuous_const.smul (continuous_id.sub continuous_const)
  have limit : Tendsto T (𝓝[ball a R] z) (𝓝[ball 0 1] (θ:E)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Tcont.continuousAt.continuousWithinAt,by
      filter_upwards [self_mem_nhdsWithin] with x hx using (scale_ball rp a x).mpr hx⟩
  exact ⟨θ,poleEq,(boundary_limit g gc bounds θ).comp limit⟩

def ballFill (a : E) (R : ℝ) (u : E → ℝ) (x : E) :=
  if x∈ball a R then extendBall a R (u ∘ pole a R) x else u x

theorem ballFill_data {R : ℝ} (rp : 0<R) (a : E) {u : E → ℝ}
    (uc : ContinuousOn u (closedBall a R)) (ub : ∀ z∈sphere a R,u z∈Icc 0 1) :
    ContinuousOn (ballFill a R u) (closedBall a R) ∧ HarmonicOnNhd (ballFill a R u) (ball a R) ∧
    EqOn u (ballFill a R u) (frontier (ball a R)) := by
  let g := u ∘ pole a R
  have pc : Continuous (pole a R) := continuous_const.add (continuous_const.smul continuous_subtype_val)
  have gc : Continuous g := uc.comp_continuous pc (fun θ => sphere_subset_closedBall (pole_mem rp a θ))
  have bounds (θ) := ub _ (pole_mem rp a θ)
  have int : Integrable g (surface E) := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := extendBall_harmonic rp a int (fun θ => (bounds θ).1)
  have out (z) (hz : z∈frontier (ball a R)) : z∉ball a R := by
    rw [frontier,isOpen_ball.interior_eq] at hz;exact hz.2
  refine ⟨?_,?_,fun z hz => by simp [ballFill,out z hz]⟩
  · apply ContinuousOn.if'
    · rintro z ⟨zcl,ze⟩
      obtain ⟨θ,poleEq,lim⟩ := extendBall_boundary rp a g gc bounds (frontier_ball_subset_sphere ze)
      have val : g θ=u z := congrArg u poleEq
      rw [val] at lim
      rw [if_neg (out z ze)]
      change Tendsto (extendBall a R g) (𝓝[closedBall a R ∩ ball a R] z) (𝓝 (u z))
      exact lim.mono_left (nhdsWithin_mono _ inter_subset_right)
    · rintro z ⟨zcl,ze⟩
      simpa only [if_neg (out z ze)] using (uc z zcl).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left)
    · exact h.continuousOn.mono inter_subset_right
    · exact uc.mono inter_subset_left
  · intro x hx
    apply (harmonicAt_congr_nhds (f₁:=extendBall a R g) ?_).mp (h x hx)
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [ballFill,g,hy]

end HallPoisson
