import TorusFaceLevels
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ContinuousMapDense
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000
abbrev torusHaar:=circleHaar.prod circleHaar
abbrev TorusFunctions:=C(AnglePair,ℂ)

def kernelSections {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1):C(AnglePair,TorusFunctions):=by
  let K(x:AnglePair):=BidiscKernel.kernel (coordinate r x.1) (coordinate a x.2)
  let Φ(x:AnglePair × AnglePair):AnglePair:=(x.2.2-x.1.2,x.2.1-x.1.1)
  have c:Continuous K:=compact_angle_kernel hr ha
  have d:Continuous Φ:=by unfold Φ;fun_prop
  exact (⟨K ∘ Φ,c.comp d⟩:C(AnglePair × AnglePair,ℂ)).curry

def torusActual (r a:ℝ)(f:AnglePair→ℂ)(u:AnglePair):ℂ:=
  ∫v,BidiscKernel.kernel (coordinate r (u.2-v.2)) (coordinate a (u.1-v.1))*f v ∂torusHaar

section KernelPairing
variable {P Q:ℝ≥0∞}[Fact (1≤P)][Fact (1≤Q)][ENNReal.HolderConjugate P Q]
def kernelLift (S:C(AnglePair,TorusFunctions)):Lp ℂ P torusHaar →L[ℂ] TorusFunctions:=
  ((ContinuousLinearMap.lsmul ℂ ℂ (E:=TorusFunctions)).lpPairing torusHaar P Q).flip
    (ContinuousMap.toLp (E:=TorusFunctions) Q torusHaar ℂ S)

theorem kernel_lift_value (S:C(AnglePair,TorusFunctions))(f:Lp ℂ P torusHaar)(w:AnglePair):
    (kernelLift (P:=P) (Q:=Q) S f) w=∫v,f v*S v w ∂torusHaar:=by
  let B:=ContinuousLinearMap.lsmul ℂ ℂ (E:=TorusFunctions)
  let k:=ContinuousMap.toLp (E:=TorusFunctions) Q torusHaar ℂ S
  change (B.lpPairing torusHaar P Q f k) w=_
  rw [B.lpPairing_eq_integral]
  have h:Integrable (fun v=>B (f v) (k v)) torusHaar:=memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp k))
  rw [ContinuousMap.integral_apply h w]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=Q) (𝕜:=ℂ) torusHaar S] with v hv
  change f v * (k v) w=f v*S v w
  rw [show k v=S v from hv]

theorem actual_lift {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)
    {f:AnglePair→ℂ}(fi:MemLp f P torusHaar):
    (kernelLift (P:=P) (Q:=Q) (kernelSections hr ha) (fi.toLp f):AnglePair→ℂ)=torusActual r a f:=by
  funext u;rw [kernel_lift_value];apply integral_congr_ae
  filter_upwards [fi.coeFn_toLp] with v hv
  rw [hv]
  change f v*BidiscKernel.kernel (coordinate r (u.2-v.2)) (coordinate a (u.1-v.1))=_
  ring
end KernelPairing

end CauchyLp
