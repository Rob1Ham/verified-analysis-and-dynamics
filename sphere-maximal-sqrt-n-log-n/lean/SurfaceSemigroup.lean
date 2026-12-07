/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import DenseDynamics
import FiniteObservations
noncomputable section
open Set Metric Filter MeasureTheory Real CapCoordinates SphericalHarmonics
open scoped Topology NNReal
namespace SphereExtension

def continuousDynamics {m:ℕ} (hm:1≤m) : DenseDynamics (Data m) (SpaceC m) where
  time := observedC
  dense := dense_orbitC hm
  contract := observedC_contract
  addData := addData
  time_add := observedC_add
  scaleData := scaleData
  time_smul := observedC_scale
  rebase := rebaseData
  time_rebase := observedC_rebase
  timeContinuous := continuous_orbitC

def integrableDynamics {m:ℕ} (hm:1≤m) : DenseDynamics (Data m) (SpaceL1 m) where
  time := observedL1
  dense := dense_orbitL1 hm
  contract := observedL1_contract hm
  addData := addData
  time_add := fun t a b => by simp only [observedL1,observedC_add,map_add]
  scaleData := scaleData
  time_smul := fun t c a => by simp only [observedL1,observedC_scale,map_smul]
  rebase := rebaseData
  time_rebase := fun t s a => by simp only [observedL1,observedC_rebase]
  timeContinuous := fun a => (inclusion m).continuous.comp (continuous_orbitC a)

/-- Real linear operators acting on all continuous sphere functions and on
all equivalence classes of surface-integrable functions, respectively. -/
def heatC {m:ℕ} (hm:1≤m) (t:ℝ≥0) : SpaceC m →L[ℝ] SpaceC m := (continuousDynamics hm).operator t

def heatL1 {m:ℕ} (hm:1≤m) (t:ℝ≥0) : SpaceL1 m →L[ℝ] SpaceL1 m := (integrableDynamics hm).operator t

@[simp] theorem heatC_on_finite {m:ℕ} (hm:1≤m) (t:ℝ≥0) (A:Data m) : heatC hm t (observedC 0 A)=observedC t A :=
  (continuousDynamics hm).evolve_on_data t A

@[simp] theorem heatL1_on_finite {m:ℕ} (hm:1≤m) (t:ℝ≥0) (A:Data m) : heatL1 hm t (observedL1 0 A)=observedL1 t A :=
  (integrableDynamics hm).evolve_on_data t A

theorem heatC_semigroup {m:ℕ} (hm:1≤m) (s t:ℝ≥0) (f:SpaceC m) : heatC hm t (heatC hm s f)=heatC hm (s+t) f :=
  (continuousDynamics hm).evolve_semigroup s t f

theorem heatL1_semigroup {m:ℕ} (hm:1≤m) (s t:ℝ≥0) (f:SpaceL1 m) : heatL1 hm t (heatL1 hm s f)=heatL1 hm (s+t) f :=
  (integrableDynamics hm).evolve_semigroup s t f

theorem heatC_initial {m:ℕ} (hm:1≤m) (f:SpaceC m) : heatC hm 0 f=f := (continuousDynamics hm).evolve_zero_time f

theorem heatL1_initial {m:ℕ} (hm:1≤m) (f:SpaceL1 m) : heatL1 hm 0 f=f := (integrableDynamics hm).evolve_zero_time f

theorem heatC_norm_le {m:ℕ} (hm:1≤m) (t:ℝ≥0) : ‖heatC hm t‖≤1 := (continuousDynamics hm).operator_norm_le t

theorem heatL1_norm_le {m:ℕ} (hm:1≤m) (t:ℝ≥0) : ‖heatL1 hm t‖≤1 := (integrableDynamics hm).operator_norm_le t

theorem heatC_strongly_continuous {m:ℕ} (hm:1≤m) (f:SpaceC m) : Continuous (fun t:ℝ≥0 => heatC hm t f) :=
  (continuousDynamics hm).strong_continuity f

theorem heatL1_strongly_continuous {m:ℕ} (hm:1≤m) (f:SpaceL1 m) : Continuous (fun t:ℝ≥0 => heatL1 hm t f) :=
  (integrableDynamics hm).strong_continuity f

theorem heatC_constant {m:ℕ} (hm:1≤m) (t:ℝ≥0) (c:ℝ) :
    heatC hm t (ContinuousMap.const (Surface m) c)=ContinuousMap.const (Surface m) c := by
  let A : Data m := ⟨Unit,FiniteHeatData.constant m c⟩
  have eq (s:ℝ≥0) : observedC s A=ContinuousMap.const (Surface m) c := ContinuousMap.ext fun x => FiniteHeatData.temperature_constant c (s:ℝ) (x:E (m+1))
  calc
    _ = heatC hm t (observedC 0 A) := congrArg (heatC hm t) (eq 0).symm
    _ = observedC t A := heatC_on_finite hm t A
    _ = _ := eq t

/-- On continuous inputs the two extension procedures represent the same
surface L¹ class at every time. -/
theorem heat_compatibility {m:ℕ} (hm:1≤m) (t:ℝ≥0) (f:SpaceC m) :
    inclusion m (heatC hm t f)=heatL1 hm t (inclusion m f) := by
  refine (dense_orbitC hm).induction_on (p:=fun f => inclusion m (heatC hm t f)=heatL1 hm t (inclusion m f)) f
    (isClosed_eq ((inclusion m).continuous.comp (heatC hm t).continuous) ((heatL1 hm t).continuous.comp (inclusion m).continuous)) ?_
  intro a
  rw [heatC_on_finite]
  exact (heatL1_on_finite hm t a).symm

theorem heatL1_constant {m:ℕ} (hm:1≤m) (t:ℝ≥0) (c:ℝ) :
    heatL1 hm t (inclusion m (ContinuousMap.const (Surface m) c))=inclusion m (ContinuousMap.const (Surface m) c) := by
  rw [←heat_compatibility,heatC_constant]

/-- The continuous-space operator preserves pointwise nonnegativity. -/
theorem heatC_nonnegative {m:ℕ} (hm:1≤m) (t:ℝ≥0) {f:SpaceC m} (pos:∀x,0≤f x) (x:Surface m) :
    0≤heatC hm t f x := by
  let c := ‖f‖
  let one := ContinuousMap.const (Surface m) c
  have cp : 0≤c := norm_nonneg _
  have bound : ‖f-one‖≤c := by
    apply (ContinuousMap.norm_le _ cp).mpr
    intro y
    change |f y-c|≤c
    have high : f y≤c := (le_abs_self _).trans (f.norm_coe_le_norm y)
    exact abs_le.mpr ⟨by linarith [pos y],by linarith⟩
  have db : ‖heatC hm t (f-one)‖≤c := ((heatC hm t).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (heatC_norm_le hm t) (norm_nonneg _)).trans (by simpa using bound))
  have point := ((heatC hm t (f-one)).norm_coe_le_norm x).trans db
  rw [map_sub,show heatC hm t one=one from heatC_constant hm t c] at point
  change |heatC hm t f x-c|≤c at point
  linarith [(abs_le.mp point).1]
end SphereExtension
