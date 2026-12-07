import MinorantReplacement
import PerronIntegral
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory HallPoisson
open scoped Topology
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable [MeasurableSpace E] [BorelSpace E]

abbrev Family (D : Set E) := {u : E → ℝ // Minorant D u}
def envelope (D : Set E) (x : E) := ⨆ i : Family D,i.val x

theorem envelope_ball {D : Set E} (i₀ : Family D) (a : E) {R : ℝ} (rp : 0<R)
    (inside : closedBall a R⊆D) : HarmonicOnNhd (envelope D) (ball a R) := by
  let f := fun (i : Family D) (θ : Dir E) => i.val (pole a R θ)
  let g := fun θ : Dir E => envelope D (pole a R θ)
  have pin (θ : Dir E) := inside (sphere_subset_closedBall (pole_mem rp a θ))
  have ranges (i : Family D) (θ : Dir E) : f i θ∈Icc 0 1 := (i.2.2.2 _ (pin θ)).1
  have upper (θ : Dir E) : BddAbove (range (fun i : Family D => f i θ)) :=
    ⟨1,by rintro _ ⟨i,rfl⟩;exact (ranges i θ).2⟩
  have cont (i : Family D) : Continuous (f i) :=
    (i.2.1.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val))
      (fun θ => subset_closure (pin θ)))
  have maxI (i j : Family D) : ∃ k : Family D,∀ θ,f k θ=max (f i θ) (f j θ) :=
    ⟨⟨_,max_minorant i.2 j.2⟩,fun _ => rfl⟩
  have pos (θ : Dir E) : 0≤g θ := (ranges i₀ θ).1.trans (le_ciSup (upper θ) i₀)
  have gbound (θ : Dir E) : g θ≤1 := by
    letI : Nonempty (Family D) := ⟨i₀⟩
    exact ciSup_le (fun i => (ranges i θ).2)
  obtain ⟨w,mono,lim⟩ := increasing_family i₀ f cont upper maxI
  have ig : Integrable g (surface E) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => (cont (w n)).aestronglyMeasurable) (.of_forall lim)
    · exact .of_forall (fun θ => by rw [Real.norm_eq_abs,abs_of_nonneg (pos θ)];exact gbound θ)
  have H := extendBall_harmonic rp a ig pos
  have eq (x) (hx : x∈ball a R) : envelope D x=extendBall a R g x := by
    let X := similarity a R⁻¹ x
    have xin : X∈ball 0 1 := (scale_ball rp a x).mpr hx
    let μ := poissonLaw X
    letI : IsProbabilityMeasure μ := law_probability xin
    have bound : BddAbove (range (fun i : Family D => i.val x)) :=
      ⟨1,by rintro _ ⟨i,rfl⟩;exact (i.2.2.2 x (inside (ball_subset_closedBall hx))).1.2⟩
    let eval := fun i : Family D => i.val x
    have fill (i : Family D) : ballFill a R i.val x=∫ θ,f i θ ∂μ := by
      rw [law_integral xin]
      simp only [ballFill,if_pos hx,extendBall,X,f,Function.comp_def]
    have represent := envelope_integral μ i₀ f cont ranges eval bound maxI
      (fun i => (minorant_replacement a rp inside i.2).2 x hx |>.trans_eq (fill i))
      (fun i => ⟨⟨_,(minorant_replacement a rp inside i.2).1⟩,(fill i).ge⟩)
    exact represent.trans (law_integral xin g)
  intro x hx
  apply (harmonicAt_congr_nhds (f₁:=extendBall a R g) ?_).mp (H x hx)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (eq y hy).symm

theorem envelope_harmonic {D : Set E} (op : IsOpen D) (sub : D⊆ball 0 1) :
    HarmonicOnNhd (envelope D) D := by
  intro x hx
  obtain ⟨r,rp,inside⟩ := Metric.isOpen_iff.mp op x hx
  have hp : 0<r/2 := by positivity
  have incl := (closedBall_subset_ball (show r/2<r by linarith)).trans inside
  exact envelope_ball ⟨_,zero_minorant sub⟩ x hp incl x (mem_ball_self hp)
end HallPerron
