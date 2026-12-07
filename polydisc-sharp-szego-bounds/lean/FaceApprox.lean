import SliceApprox
import BoundedDisk

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace NormalFace
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardySeries HardyDilation

theorem face_le {n:ℕ} (h:Fin n) : face h≤surface n :=
  Finset.single_le_sum (fun _ _=>bot_le) (Finset.mem_univ h)

theorem face_L1 {n:ℕ} (h:Fin (n+1)) (f:L2 (n+1)) :
    ∀ᵐ a ∂transverse n,Integrable (fun w=>f (insert h a w)) circle := by
  have int:Integrable (fun z=>f z) (face h):=((Lp.memLp f).integrable (by norm_num)).mono_measure (face_le h)
  exact (((chart_coordinates h).integrable_comp int.aestronglyMeasurable).mpr int).prod_right_ae

theorem face_approx {n:ℕ} (h:Fin (n+1)) {f:L2 (n+1)} (p:ℕ→L2 (n+1))
    (hb:∀m,‖p m-f‖<(1/2:ℝ)^m) :
    ∀ᵐ a ∂transverse n,Tendsto (fun m=>∫⁻ w,‖p m (insert h a w)-f (insert h a w)‖ₑ ∂circle)
      atTop (𝓝 0) := by
  let q (m:ℕ) (z:V (n+1)):=‖p m z-f z‖ₑ
  have hm (m:ℕ):AEMeasurable (q m) (face h):=
    (((Lp.aestronglyMeasurable (p m)).sub (Lp.aestronglyMeasurable f)).mono_measure (face_le h)).eNorm
  apply ae_integrals_to_zero (fun m=>(hm m).comp_quasiMeasurePreserving (chart_coordinates h).quasiMeasurePreserving)
  apply ne_top_of_le_ne_top (summable_errors f p hb)
  apply tsum_le_tsum
  intro m
  exact ((chart_coordinates h).lintegral_comp' (hm m)).le.trans (lintegral_mono' (face_le h) le_rfl)

theorem insert_diff {n:ℕ} (h:Fin (n+1)) (a:Fin n→ℂ) : Differentiable ℂ (insert h a) := by
  apply differentiable_pi.mpr
  exact h.succAboveCases (α:=fun i=>Differentiable ℂ (fun w=>insert h a w i))
    (by simpa [insert] using (differentiable_id (𝕜:=ℂ) (E:=ℂ))) (fun j=>by simpa [insert] using (differentiable_const (a j) (𝕜:=ℂ) (E:=ℂ)))

def ordinaryPolynomial {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) (z:V n) :=
  ∑ j∈s,c j*multi j z

theorem eval_polynomial {n:ℕ} (hn:0<n) (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) {z:V n} (hz:∀i,‖z i‖<1) :
    extension (polyLift s c) z=ordinaryPolynomial s c z := by
  rw [extension_pairing hn _ hz,polyLift,polynomial_pairing hn hz]
  rfl

theorem polynomial_diff {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    Differentiable ℂ (ordinaryPolynomial s c) := by
  unfold ordinaryPolynomial
  exact Differentiable.fun_sum (fun j _ => (multi_diff j).const_mul (c j))

theorem slice_eval {n:ℕ} (h:Fin (n+1)) {f:L2 (n+1)} (hf:f∈hardy (n+1)) :
    ∀ᵐ a ∂transverse n,∀w:ℂ,‖w‖<1→
    extension f (insert h a w)=diskPoisson (fun v=>f (insert h a v)) w := by
  have hn:0<n+1:=Nat.zero_lt_succ n
  obtain ⟨p,mem,bd,lim⟩:=polynomial_sequence hf
  choose s c rep using mem
  have rep' (m:ℕ) : p m=polyLift (s m) (c m) := Lp.ext ((rep m).trans (polynomial_lift ..).symm)
  have versions (m:ℕ) : ∀ᵐ a ∂transverse n,∀ᵐ v ∂circle, p m (insert h a v)=ordinaryPolynomial (s m) (c m) (insert h a v) := by
    have onFace:∀ᵐ z ∂face h, p m z=ordinaryPolynomial (s m) (c m) z := (ae_mono (face_le h)) (rep m)
    have onProd:∀ᵐ z ∂(transverse n).prod circle, p m (insert h z.1 z.2)=ordinaryPolynomial (s m) (c m) (insert h z.1 z.2) := (chart_coordinates h).quasiMeasurePreserving.ae onFace
    exact Measure.ae_ae_of_ae_prod onProd
  filter_upwards [transverse_inside n,face_L1 h f,face_approx h p bd,
    ae_all_iff.mpr (fun m=>face_L1 h (p m)),ae_all_iff.mpr versions] with a ha hi near ints eqa
  intro w hw
  have hz := insert_inside h ha hw
  have extlim:=extension_pointwise hn lim hz
  have dlim:=disk_l1_continuity hi ints near hw
  apply tendsto_nhds_unique extlim
  apply dlim.congr
  intro m
  let P:=fun v=>ordinaryPolynomial (s m) (c m) (insert h a v)
  have dh:DiffContOnCl ℂ P (ball 0 1) := ((polynomial_diff (s m) (c m)).comp (insert_diff h a)).diffContOnCl
  have pi:Integrable P circle:=(ints m).congr (eqa m)
  calc diskPoisson (fun v=>p m (insert h a v)) w = diskPoisson P w := by
         rw [disk_integral (ints m) hw,disk_integral pi hw]
         apply congrArg (fun x:ℂ=>(2*Real.pi)⁻¹ • x)
         exact integral_congr_ae ((eqa m).mono (fun v eq=>congrArg (fun x:ℂ=>poissonKernel 0 w v • x) eq))
       _ = P w := disk_reproduces dh hw
       _ = extension (p m) (insert h a w) := by
         rw [rep' m,eval_polynomial hn _ _ hz]

end NormalFace
