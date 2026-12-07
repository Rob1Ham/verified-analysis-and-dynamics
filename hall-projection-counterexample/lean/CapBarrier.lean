import RimBarrier
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
noncomputable section
open Real Complex InnerProductSpace Set Filter Metric Module Submodule
open scoped Topology RealInnerProductSpace Laplacian
namespace HallRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive local barrier, with superharmonicity expressed by comparison on every
relatively compact open test set. Continuity and strict positivity on the punctured
closed neighborhood imply the usual boundary lower limits. -/
def hasLocalBarrier (D : Set E) (p : E) := ∃ (δ : ℝ) (B : E → ℝ),0<δ ∧ Continuous B ∧ B p=0 ∧
  (∀ x∈closure D∩closedBall p δ,x≠p → 0<B x) ∧
  ∀ (U : Set E),IsOpen U → IsCompact (closure U) → closure U⊆D∩ball p δ →
  ∀ (g : E → ℝ),ContinuousOn g (closure U) → HarmonicOnNhd g U →
  (∀ y∈frontier U,g y≤B y) → ∀ y∈U,g y≤B y

theorem local_cut_barrier {R a b : ℝ} (rp : 0<R) (bp : 0<b) (bsq : b^2=1-a^2)
    (u p : E) (hu : ‖u‖=1) (hp : planeCoord R a b u p=0) (D : Set E)
    (avoids : ∀ᶠ x in 𝓝 p,x∈D → planeCoord R a b u x∈slitPlane) : hasLocalBarrier D p := by
  let Z := planeCoord R a b u
  let r := fun x => rootRadius (Z x)
  let d : ℝ := finrank ℝ E
  let k := gramFactor R a b
  let A := curvatureFactor R a b d
  have zc : Continuous Z := (plane_smooth R a b u).continuous
  have rc : Continuous r := (Real.continuous_rpow_const (by norm_num : 0≤(1/4:ℝ))).comp zc.norm
  have root0 : r p=0 := by simp [r,Z,hp,rootRadius,Real.zero_rpow (by norm_num : (1/4:ℝ)≠0)]
  have z0 : Z p=0 := hp
  have cK : Continuous (fun x => k*‖Z x‖) := continuous_const.mul zc.norm
  have cA : Continuous (fun x => A*(r x)^4) := continuous_const.mul (rc.pow 4)
  have cD : Continuous (fun x => 8*d*(r x)^6) := continuous_const.mul (rc.pow 6)
  have nh : ∀ᶠ x in 𝓝 p,x∈D → Δ (rimBarrier R a b u p) x<0 := by
    filter_upwards [avoids,cK.continuousAt.eventually_lt_const (by simp [z0] : k*‖Z p‖<(1/4:ℝ)),
      rc.continuousAt.eventually_lt_const (by simp [root0] : r p<1),
      cA.continuousAt.eventually_lt_const (by norm_num [root0] : A*r p^4<1/256),
      cD.continuousAt.eventually_lt_const (by norm_num [root0] : 8*d*r p^6<1/256)] with x sl xK xr xA xd hx
    exact barrier_trace_negative rp bp bsq (stdOrthonormalBasis ℝ E) u p x hu (sl hx) xK.le xr.le
      (by simpa [d,A] using xA.le) (by simpa [d] using xd.le)
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp (avoids.and nh)
  let B := rimBarrier R a b u p
  refine ⟨δ,B,dp,barrier_continuous ..,?_,?_,?_⟩
  · norm_num [B,rimBarrier,physicalQuarter,hp,quarterReal,cpower]
  · intro x _ ne
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  · intro U ou cu inside g gc harm bounds
    apply strict_comparison (D:=D∩ball p δ) (barrier_continuous ..) _ _ ou cu inside gc harm bounds
    · rintro x ⟨hD,near⟩
      exact barrier_smooth u p x ((sub near).1 hD)
    · rintro x ⟨hD,near⟩;exact (sub near).2 hD

theorem cut_complement {R a b : ℝ} (rp : 0<R) (bp : 0<b) (u x : E) :
    planeCoord R a b u x∈slitPlane ↔ ¬(‖x‖=R ∧ a*R≤ inner ℝ u x) := by
  rw [←cut_iff rp bp]
  change 0<(planeCoord R a b u x).re ∨ (planeCoord R a b u x).im≠0 ↔ _
  simp [planeCoord];tauto

theorem cut_zero {R a b : ℝ} (u p : E) (atR : ‖p‖=R) (edge : inner ℝ u p=a*R) :
    planeCoord R a b u p=0 := by simp [planeCoord,tangentCoord,normalCoord,atR,edge]

theorem unit_perpendicular (h : 2≤finrank ℝ E) {p : E} (nz : p≠0) :
    ∃ u : E, ‖u‖=1 ∧ inner ℝ u p=0 := by
  let V := (ℝ ∙ p)ᗮ
  have dim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
  rw [finrank_span_singleton nz] at dim
  have positive : 0<finrank ℝ V := by dsimp only [V];omega
  obtain ⟨v,nonzero⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℝ) (M:=V)).mp positive
  have vne : (v:E)≠0 := by exact_mod_cast nonzero
  have pn := norm_pos_iff.mpr vne
  refine ⟨‖(v:E)‖⁻¹ • (v:E),?_,?_⟩
  · simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pn.le),pn.ne']
  · rw [real_inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property,mul_zero]

theorem spherical_cap_barrier {R a : ℝ} (rp : 0<R) (lo : -1<a) (hi : a<1)
    (dim : 2≤finrank ℝ E) (u p : E) (hu : ‖u‖=1) (atR : ‖p‖=R) (side : a*R≤ inner ℝ u p)
    (D : Set E) (avoids : ∀ x∈D,¬(‖x‖=R ∧ a*R≤ inner ℝ u x)) : hasLocalBarrier D p := by
  rcases eq_or_lt_of_le side with edge|interior
  · let b := √(1-a^2)
    have positive : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr hi) (show 0<1+a by linarith)]
    have bp : 0<b := Real.sqrt_pos.mpr positive
    apply local_cut_barrier rp bp (Real.sq_sqrt positive.le) u p hu (cut_zero u p atR edge.symm) D
    exact Eventually.of_forall (fun x hx => (cut_complement rp bp u x).2 (avoids x hx))
  · have pnorm : 0<‖p‖ := atR.symm ▸ rp
    obtain ⟨v,unit,ortho⟩ := unit_perpendicular dim (norm_pos_iff.mp pnorm)
    have edge : inner ℝ v p=0*R := by simpa using ortho
    apply local_cut_barrier (a:=0) (b:=1) rp (by norm_num) (by norm_num) v p unit (cut_zero v p atR edge) D
    have near := (innerSL ℝ u).continuous.continuousAt.eventually_const_lt interior
    filter_upwards [near] with x inside hx
    apply (cut_complement rp (by norm_num : (0:ℝ)<1) v x).2
    rintro ⟨eq,_⟩
    exact avoids x hx ⟨eq,inside.le⟩

end HallRim
