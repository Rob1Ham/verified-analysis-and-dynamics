import CapBarrier
import GridProjection
import VisitsLocal
noncomputable section
open Set Real NormedSpace Metric InnerProductSpace Module
open scoped Topology RealInnerProductSpace Laplacian
namespace HallRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem outer_barrier (dim : 0<finrank ℝ E) (p : E) (hp : ‖p‖=1) (D : Set E)
    (inside : D⊆ball 0 1) : hasLocalBarrier D p := by
  let q := fun x : E => ‖x‖^2
  let h := fun x : E => ‖x-p‖^2
  let B := (fun _ : E => (2:ℝ))-(q+q)+h
  have qc : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  have hc : ContDiff ℝ 2 h := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have bc : ContDiff ℝ 2 B := (contDiff_const.sub (qc.add qc)).add hc
  have neg (x : E) : Δ B x<0 := by
    let e := stdOrthonormalBasis ℝ E
    have dq : Δ q x=2*(finrank ℝ E:ℝ) := by simpa [q,e] using squared_laplacian (0:E) x e
    have dh : Δ h x=2*(finrank ℝ E:ℝ) := by simpa [h,e] using squared_laplacian p x e
    let c : E → ℝ := fun _ => 2
    have cs : ContDiffAt ℝ 2 c x := contDiffAt_const
    have qs : ContDiffAt ℝ 2 (q+q) x := qc.contDiffAt.add qc.contDiffAt
    have ds : ContDiffAt ℝ 2 (c-(q+q)) x := cs.sub qs
    change Δ ((c-(q+q))+h) x<0
    rw [ds.laplacian_add hc.contDiffAt]
    try simp only [Pi.add_apply]
    rw [cs.laplacian_sub qs]
    try simp only [Pi.sub_apply]
    rw [qc.contDiffAt.laplacian_add qc.contDiffAt]
    try simp only [Pi.add_apply]
    have zero : Δ c x=0 := by simp [c,laplacian_const]
    rw [zero,dq,dh]
    have dp : 0<(finrank ℝ E:ℝ) := by exact_mod_cast dim
    linarith
  refine ⟨1,B,by norm_num,bc.continuous,by norm_num [B,q,h,hp],?_,?_⟩
  · intro x hx ne
    have bound : ‖x‖≤1 := by
      have subset : closure D⊆closedBall 0 1 := closure_minimal (inside.trans ball_subset_closedBall) isClosed_closedBall
      simpa [mem_closedBall] using subset hx.1
    have sq := pow_le_pow_left₀ (norm_nonneg x) bound 2
    have diff := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    change 0<2-(‖x‖^2+‖x‖^2)+‖x-p‖^2
    nlinarith
  · intro U ou cu incl g gc harm bd
    exact strict_comparison bc.continuous (fun _ _ => bc.contDiffAt) (fun y _ => neg y) ou cu incl gc harm bd

theorem cap_description {R α : ℝ} (rp : 0<R) (pos : 0<α) {u : E} (hu : ‖u‖=1) (x : E) :
    (∃ θ : E,‖θ‖=1 ∧ ‖θ-u‖≤α ∧ x=R • θ) ↔
      ‖x‖=R ∧ (1-α^2/2)*R≤ inner ℝ u x := by
  have ang (θ : E) (hθ : ‖θ‖=1) : ‖θ-u‖≤α ↔ 1-α^2/2≤ inner ℝ u θ := by
    have ii := norm_sub_sq_real θ u
    rw [hu,hθ,real_inner_comm u θ] at ii
    constructor
    · intro a;have b := pow_le_pow_left₀ (norm_nonneg _) a 2;nlinarith
    · intro a;nlinarith only [ii,a,pos,norm_nonneg (θ-u)]
  constructor
  · rintro ⟨θ,hθ,dist,rfl⟩
    have hi := (ang θ hθ).mp dist
    exact ⟨by simp [norm_smul,hθ,abs_of_pos rp],by rw [real_inner_smul_right];nlinarith only [mul_le_mul_of_nonneg_left hi rp.le]⟩
  · rintro ⟨norm,half⟩
    let θ := R⁻¹ • x
    have unit : ‖θ‖=1 := by simp [θ,norm_smul,norm,abs_of_pos rp,rp.ne']
    have eq : x=R • θ := by simp [θ,smul_smul,rp.ne']
    refine ⟨θ,unit,(ang θ unit).mpr ?_,eq⟩
    conv_rhs at half => rw [eq,real_inner_smul_right]
    exact (mul_le_mul_iff_of_pos_right rp).mp (by simpa only [mul_comm R] using half)

end HallRim
namespace HallGrid
open HallRim
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [ExtraDimensions]

theorem actual_boundary_regular (n : ℕ) (p : Vec (dimension n))
    (point : p∈obstacle (mesh n) (capChord n) (shellRadius n) ∨ ‖p‖=1) :
    hasLocalBarrier (ball (0:Vec (dimension n)) 1 \ obstacle (mesh n) (capChord n) (shellRadius n)) p := by
  have dn : 1<dimension n := one_lt_dimension n
  have dim : 2≤finrank ℝ (Vec (dimension n)) := by simpa using (show 2≤dimension n by omega)
  rcases point with ⟨k,hk,θ,tunit,chord,point⟩|onSphere
  · let R := shellRadius n k
    let u := normalize (lattice k)
    let α := capChord n
    have rp : 0<R := by have := (radius_bounds hk).1;dsimp [R];linarith
    have un : ‖u‖=1 := by
      apply norm_normalize
      intro zero
      apply hk.1
      funext i
      have eq := congrArg (fun x : Vec (dimension n) => x i) zero
      change (k i:ℝ)=0 at eq
      exact_mod_cast eq
    have K : (1:ℝ)≤scaleK n := by exact_mod_cast scaleK_pos n
    have F : (1:ℝ)≤frequency n (n-1) := by exact_mod_cast frequency_pos n (n-1)
    have sqrt : 1≤Real.sqrt (dimension n) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤dimension n by exact_mod_cast dn.le)
    have den : 1≤(scaleK n:ℝ)*frequency n (n-1)*Real.sqrt (dimension n) := by
      calc (1:ℝ)=1*1*1 := by norm_num
           _ ≤ _ := by gcongr
    have ap : 0<α := by dsimp [α,capChord];exact div_pos one_pos (by linarith)
    have a1 : α≤1 := (div_le_one (zero_lt_one.trans_le den)).mpr den
    have src := (cap_description rp ap un p).mp ⟨θ,tunit,chord,point⟩
    apply spherical_cap_barrier rp (by nlinarith only [sq_nonneg α,pow_le_pow_left₀ ap.le a1 2])
      (by nlinarith only [sq_pos_of_pos ap]) dim u p un src.1 src.2
    intro x hx eq
    obtain ⟨v,vunit,cl,xeq⟩ := (cap_description rp ap un x).mpr eq
    exact hx.2 ⟨k,hk,v,vunit,cl,xeq⟩
  · exact outer_barrier (by omega) p onSphere _ diff_subset

end HallGrid
