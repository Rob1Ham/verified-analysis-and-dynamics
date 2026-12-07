import FaceProjection
import BergmanProjection
import SurfaceProjection
noncomputable section
open Set MeasureTheory Filter Complex Function Metric Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity ProductCauchy PolydiscBergman CauchyLp

def faceAmplitude {n:ℕ} (i:Fin n) (a b:J n) :=
  if b≤a then faceCoefficient i a (a-b) else 0

theorem projected_face_as_mode {n:ℕ} (i:Fin n) (a b:J n) :
    (SzegoSection.hardy n).starProjection (faceInput 2 i a b)=faceAmplitude i a b • mode (a-b) := by
  rw [projected_face_mode]
  unfold faceAmplitude
  split_ifs <;> simp

theorem actual_bidisc_modes {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)] (i:Fin 2)(a b:J 2) :
    (boundedSzego p hp (faceInput (ENNReal.ofReal p) i a b):BidiscPoint→ℂ)=ᵐ[surface 2]
      (fun z=>faceAmplitude i a b*monomial (a-b) z) := by
  have same:(faceInput (ENNReal.ofReal p) i a b:BidiscPoint→ℂ)=ᵐ[surface 2] faceInput 2 i a b :=
    (data_mem _ i a b).coeFn_toLp.trans (data_mem 2 i a b).coeFn_toLp.symm
  have compare:=agrees_with_orthogonal p hp _ _ same
  rw [projected_face_as_mode] at compare
  apply compare.trans ((Lp.coeFn_smul _ _).trans ?_)
  filter_upwards [mode_ae (a-b)] with z hz
  change faceAmplitude i a b*mode (a-b) z=_
  rw [hz];rfl

def diskAmplitude (a b:ℕ):ℂ:=if b≤a then ((a-b+1:ℕ):ℂ)/((a:ℂ)+1) else 0

theorem mixed_mem (P:ℝ≥0∞) (a b:ℕ) : MemLp (BidiscOrthogonality.mixed a b) P disk :=
  MemLp.of_bound (PolydiscBergman.mixed_cont a b).aestronglyMeasurable 1
    (disk_support.mono fun _ hz=>PolydiscBergman.mixed_size a b hz.le)

def diskInput (P:ℝ≥0∞) (a b:ℕ) : DiskLp P := (mixed_mem P a b).toLp _

theorem actual_disc_modes {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)] (a b:ℕ) :
    (diskOperator p hp (diskInput (ENNReal.ofReal p) a b):ℂ→ℂ)=ᵐ[disk]
      (fun z=>diskAmplitude a b*z^(a-b)) := by
  apply (disk_operator_rep hp _).trans
  filter_upwards [disk_support] with z hz
  unfold diskInput
  rw [congr_input (mixed_mem (ENNReal.ofReal p) a b).coeFn_toLp,bergman_mixed a b hz,diskAmplitude]
  split_ifs <;> simp

end PolydiscSurface
