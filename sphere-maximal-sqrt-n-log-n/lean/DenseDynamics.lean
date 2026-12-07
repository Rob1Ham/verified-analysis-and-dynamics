/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace SphereExtension

/-- Data of a norm-contractive linear evolution on a dense set of represented
vectors. Repeated or nonunique representations are explicitly allowed. -/
structure DenseDynamics (I F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  time : ℝ≥0 → I → F
  dense : DenseRange (time 0)
  contract : ∀ t a b,dist (time t a) (time t b)≤dist (time 0 a) (time 0 b)
  addData : I → I → I
  time_add : ∀ t a b,time t (addData a b)=time t a+time t b
  scaleData : ℝ → I → I
  time_smul : ∀ t c a,time t (scaleData c a)=c • time t a
  rebase : ℝ≥0 → I → I
  time_rebase : ∀ t s a,time t (rebase s a)=time (s+t) a
  timeContinuous : ∀a,Continuous (fun t => time t a)

namespace DenseDynamics
variable {I F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (D:DenseDynamics I F)

private def lift (t:ℝ≥0) (x:range (D.time 0)) := D.time t x.property.choose

omit [CompleteSpace F] in
private theorem lift_lip (t:ℝ≥0) : LipschitzWith 1 (D.lift t) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (D.time t a.property.choose) (D.time t b.property.choose) ≤ (1:ℝ≥0)*dist (a:F) (b:F)
  simpa only [NNReal.coe_one,one_mul,a.property.choose_spec,b.property.choose_spec] using
    D.contract t a.property.choose b.property.choose

/-- The unique continuous extension from the spectra of finite initial data. -/
def evolve (t:ℝ≥0) : F → F := D.dense.extend (D.lift t)

theorem evolve_lipschitz (t:ℝ≥0) : LipschitzWith 1 (D.evolve t) := D.dense.lipschitzWith_extend (D.lift_lip t)

theorem evolve_on_data (t:ℝ≥0) (a:I) : D.evolve t (D.time 0 a)=D.time t a := by
  let r : range (D.time 0) := ⟨D.time 0 a,⟨a,rfl⟩⟩
  have ev := D.dense.extend_eq (D.lift_lip t).continuous r
  change D.evolve t (D.time 0 a)=D.lift t r at ev
  rw [ev]
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  exact (D.contract t r.property.choose a).trans (by rw [r.property.choose_spec];exact dist_self _ |>.le)

theorem evolve_zero_time (x:F) : D.evolve 0 x=x := by
  refine D.dense.induction_on (p:=fun x => D.evolve 0 x=x) x (isClosed_eq (D.evolve_lipschitz 0).continuous continuous_id) ?_
  exact D.evolve_on_data 0

theorem evolve_semigroup (s t:ℝ≥0) (x:F) : D.evolve t (D.evolve s x)=D.evolve (s+t) x := by
  refine D.dense.induction_on (p:=fun x => D.evolve t (D.evolve s x)=D.evolve (s+t) x) x (isClosed_eq ((D.evolve_lipschitz t).continuous.comp (D.evolve_lipschitz s).continuous) (D.evolve_lipschitz _).continuous) ?_
  intro a
  rw [D.evolve_on_data,D.evolve_on_data]
  have at0 : D.time 0 (D.rebase s a)=D.time s a := by simpa using D.time_rebase 0 s a
  rw [←at0,D.evolve_on_data,D.time_rebase]

theorem evolve_add (t:ℝ≥0) (x y:F) : D.evolve t (x+y)=D.evolve t x+D.evolve t y := by
  have c := (D.evolve_lipschitz t).continuous
  refine D.dense.induction_on₂ (p:=fun x y => D.evolve t (x+y)=D.evolve t x+D.evolve t y) (isClosed_eq (c.comp (continuous_fst.add continuous_snd)) ((c.comp continuous_fst).add (c.comp continuous_snd))) ?_ x y
  intro a b
  rw [←D.time_add,D.evolve_on_data,D.time_add,D.evolve_on_data,D.evolve_on_data]

theorem evolve_smul (t:ℝ≥0) (r:ℝ) (x:F) : D.evolve t (r • x)=r • D.evolve t x := by
  have c := (D.evolve_lipschitz t).continuous
  refine D.dense.induction_on (p:=fun x => D.evolve t (r • x)=r • D.evolve t x) x (isClosed_eq (c.comp (continuous_const.smul continuous_id)) (continuous_const.smul c)) ?_
  intro a
  rw [←D.time_smul,D.evolve_on_data,D.time_smul,D.evolve_on_data]

/-- Continuous linear contraction, now acting on every element of F. -/
def operator (t:ℝ≥0) : F →L[ℝ] F where
  toFun := D.evolve t
  map_add' := D.evolve_add t
  map_smul' := D.evolve_smul t
  cont := (D.evolve_lipschitz t).continuous

theorem operator_norm_le (t:ℝ≥0) : ‖D.operator t‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := (D.evolve_lipschitz t).dist_le_mul x 0
  change dist ((D.operator t) x) ((D.operator t) 0) ≤ _ at h
  simpa using h

/-- Strong continuity follows from the same contraction at every time and
continuity of each represented input orbit, by approximation at the initial time. -/
theorem strong_continuity (x:F) : Continuous (fun t => D.operator t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  obtain ⟨y,near,⟨a,rfl⟩⟩ := Metric.dense_iff.mp D.dense x (ε/3) (by linarith)
  have close : dist (D.time 0 a) x<ε/3 := near
  obtain ⟨δ,dp,control⟩ := Metric.continuousAt_iff.mp (D.timeContinuous a).continuousAt (ε/3) (by linarith)
  refine ⟨δ,dp,fun s hs => ?_⟩
  have a1 := (D.evolve_lipschitz s).dist_le_mul x (D.time 0 a)
  have a2 := (D.evolve_lipschitz t).dist_le_mul (D.time 0 a) x
  rw [D.evolve_on_data,NNReal.coe_one,one_mul,dist_comm x] at a1
  rw [D.evolve_on_data,NNReal.coe_one,one_mul] at a2
  have mid := control hs
  change dist (D.time s a) (D.time t a)<ε/3 at mid
  change dist (D.evolve s x) (D.evolve t x)<ε
  linarith only [dist_triangle (D.evolve s x) (D.time s a) (D.evolve t x),
    dist_triangle (D.time s a) (D.time t a) (D.evolve t x),a1,a2,mid,close]
end DenseDynamics
end SphereExtension
