import PerronClasses
import DirichletValue
noncomputable section
open Real InnerProductSpace Metric Set Filter HallGrid HallBrownian
open scoped Laplacian Topology
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def major (x : E) := 8*(1-‖x‖^2)

def Minorant (D : Set E) (v : E → ℝ) := ContinuousOn v (closure D) ∧ subOn D v ∧
  ∀ x∈D,v x∈Icc 0 1 ∧ v x≤major x

theorem zero_minorant [Nontrivial E] {D : Set E} (sub : D⊆ball 0 1) : Minorant D (fun _ => 0) := by
  refine ⟨continuousOn_const,subOn_of_harmonic (harmonicOnNhd_const 0),?_⟩
  intro x hx
  have norm := mem_ball_zero_iff.mp (sub hx)
  refine ⟨⟨le_rfl,zero_le_one⟩,?_⟩
  dsimp [major]
  nlinarith [norm_nonneg x]

theorem max_minorant [Nontrivial E] {D : Set E} {u v : E → ℝ} (hu : Minorant D u) (hv : Minorant D v) :
    Minorant D (fun x => max (u x) (v x)) := by
  refine ⟨hu.1.sup hv.1,subOn_max hu.2.1 hv.2.1,?_⟩
  intro x h
  obtain ⟨⟨u0,u1⟩,uq⟩ := hu.2.2 x h
  obtain ⟨⟨v0,v1⟩,vq⟩ := hv.2.2 x h
  exact ⟨⟨u0.trans (le_max_left ..),max_le u1 v1⟩,max_le uq vq⟩

theorem major_strict [Nontrivial E] (x : E) : Δ (major : E → ℝ) x<0 := by
  let q := fun y : E => ‖y-(0:E)‖^2
  have Q : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  let f := (fun _ : E => (1:ℝ))-q
  have F : ContDiff ℝ 2 f := contDiff_const.sub Q
  have eq : (major : E → ℝ)= (8:ℝ) • f := by funext z;simp [major,f,q]
  rw [eq]
  change Δ ((8:ℝ) • f) x<0
  rw [laplacian_smul _ F.contDiffAt,
    show Δ f x=0-Δ q x from (contDiffAt_const.laplacian_sub Q.contDiffAt).trans (by simp),
    HallRim.squared_laplacian (0:E) x (stdOrthonormalBasis ℝ E)]
  simp only [Fintype.card_fin,zero_sub,smul_eq_mul]
  have dim : 0<(Module.finrank ℝ E:ℝ) := by exact_mod_cast Module.finrank_pos
  linarith

theorem major_smooth : ContDiff ℝ 2 (major : E → ℝ) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))

end HallPerron
