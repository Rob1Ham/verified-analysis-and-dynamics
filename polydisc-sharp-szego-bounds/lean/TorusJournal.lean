import TorusDensity
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem variable_arclength (g:Angle→ℂ):
    (∫v in -Real.pi..Real.pi,g (v:Angle))=(2*Real.pi) • (∫v,g v ∂circleHaar):=by
  let T:=2*Real.pi
  have tp:0<T:=by dsimp [T];positivity
  have full:=AddCircle.intervalIntegral_preimage T (-Real.pi) g
  rw [show -Real.pi+T=Real.pi by dsimp [T];ring] at full
  rw [full,AddCircle.integral_haarAddCircle,smul_smul,mul_inv_cancel₀ tp.ne',one_smul]

def journalTorus (r a:ℝ)(f:AnglePair→ℂ)(q:AnglePair):ℂ:=
  ∫v in -Real.pi..Real.pi,∫w in -Real.pi..Real.pi,
      BidiscKernel.kernel (coordinate r (q.2-(w:Angle))) (coordinate a (q.1-(v:Angle)))*f ((v:Angle),(w:Angle))

theorem journal_torus_value {r a p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(fi:MemLp f (ENNReal.ofReal p) torusHaar):
    journalTorus r a f=(2*Real.pi)^2 • torusActual r a f:=by
  funext u
  let K(x:AnglePair):=BidiscKernel.kernel (coordinate r x.1) (coordinate a x.2)
  let Φ(v:AnglePair):AnglePair:=(u.2-v.2,u.1-v.1)
  have k:Continuous K:=compact_angle_kernel hr ha
  have x:Continuous Φ:=by unfold Φ;fun_prop
  have kx:Continuous (K ∘ Φ):=k.comp x
  obtain ⟨D,b⟩:=isCompact_univ.exists_bound_of_continuousOn kx.continuousOn
  have pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have ig:Integrable (fun v:AnglePair=>K (Φ v)*f v) torusHaar:=(fi.integrable pi).bdd_mul kx.aestronglyMeasurable (Eventually.of_forall (fun v=>b v (mem_univ _)))
  let G(v w:Angle):=K (Φ (v,w))*f (v,w)
  have inner(v:Angle):(∫w in -Real.pi..Real.pi,G v (w:Angle))=(2*Real.pi) • ∫w,G v w ∂circleHaar:=variable_arclength (G v)
  have outer:=variable_arclength (fun v=>∫w,G v w ∂circleHaar)
  change (∫v in -Real.pi..Real.pi,∫w in -Real.pi..Real.pi,G (v:Angle) (w:Angle))=
    (2*Real.pi)^2 • (∫v,K (Φ v)*f v ∂torusHaar)
  simp_rw [inner]
  rw [intervalIntegral.integral_smul,outer,smul_smul,←sq,integral_prod _ ig]

theorem journal_torus_depth {r a t τ p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(pos:0<t+τ)(hp:1<p)
    (gain:(t≤1-a ∧ τ≤1-a) ∨ (t≤1-r ∧ τ≤1-r)) {f:AnglePair→ℂ}(fi:MemLp f (ENNReal.ofReal p) torusHaar):
    eLpNorm (journalTorus r a f) (ENNReal.ofReal p) torusHaar≤
      ENNReal.ofReal (4096*exponentLoss p/(t+τ))*eLpNorm f (ENNReal.ofReal p) torusHaar:=by
  rw [journal_torus_value hr ha hp fi,eLpNorm_const_smul,←ofReal_norm,Real.norm_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (torus_depth_bound hr ha pos hp gain fi) (by positivity)).trans_eq
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2;field_simp [Real.pi_ne_zero,pos.ne'];ring

theorem journal_same_face {ε t τ p:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)(hτ:τ∈Icc 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(fi:MemLp f (ENNReal.ofReal p) torusHaar):
    eLpNorm (journalTorus (1-ε) ((1-t)*(1-τ)) f) (ENNReal.ofReal p) torusHaar≤
      ENNReal.ofReal (4096*exponentLoss p/(t+τ))*eLpNorm f (ENNReal.ofReal p) torusHaar:=by
  have g:(t≤1-(1-t)*(1-τ) ∧ τ≤1-(1-t)*(1-τ)):=⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.mpr ht.2)],by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hτ.2)]⟩
  apply journal_torus_depth ⟨sub_nonneg.mpr he.2,by linarith [he.1]⟩ ⟨mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hτ.2),by linarith [ht.1,g.1]⟩ (by linarith [ht.1,hτ.1]) hp (Or.inl g) fi

theorem journal_opposite_face {ε t τ p:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)(hτ:τ∈Icc 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(fi:MemLp f (ENNReal.ofReal p) torusHaar):
    eLpNorm (journalTorus ((1-ε)*(1-τ)) (1-t) f) (ENNReal.ofReal p) torusHaar≤
      ENNReal.ofReal (4096*exponentLoss p/(t+τ))*eLpNorm f (ENNReal.ofReal p) torusHaar:=by
  have d:(τ≤1-(1-ε)*(1-τ) ∧ ε≤1-(1-ε)*(1-τ)):=⟨by nlinarith [mul_nonneg he.1.le (sub_nonneg.mpr hτ.2)],by nlinarith [mul_nonneg hτ.1 (sub_nonneg.mpr he.2)]⟩
  apply journal_torus_depth ⟨mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr hτ.2),by linarith [he.1,d.2]⟩ ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩ (by linarith [ht.1,hτ.1]) hp _ fi
  rcases le_total τ t with s|s
  · left;simp [s]
  · right;exact ⟨s.trans d.1,d.1⟩

end CauchyLp
