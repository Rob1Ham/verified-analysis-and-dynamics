/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import CapEstimates
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open Set MeasureTheory Metric Real
open scoped Pointwise InnerProductSpace ENNReal
namespace ConeSurface
open SphericalCapBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open cap on the actual unit sphere, measured with the ambient chordal distance. -/
def cap (x : sphere (0:E) 1) (t:ℝ) : Set (sphere (0:E) 1) :=
  {y | ‖(y:E)-(x:E)‖ < t}

theorem unit_norm (x : sphere (0:E) 1) : ‖(x:E)‖=1 := by
  simpa [mem_sphere,dist_zero_right] using x.property

theorem chord {u x : sphere (0:E) 1} {t:ℝ} (tp:0<t) :
    u∈cap x t ↔ 1-t^2/2 < ⟪(u:E),(x:E)⟫_ℝ := by
  have id:=norm_sub_sq_real (u:E) (x:E)
  rw [unit_norm,unit_norm] at id
  change ‖(u:E)-(x:E)‖<t ↔ _
  constructor
  · intro h; nlinarith [sq_lt_sq' (by linarith [norm_nonneg ((u:E)-(x:E))]) h]
  · intro h; by_contra! ht
    nlinarith [sq_le_sq' (by linarith [norm_nonneg ((u:E)-(x:E))]) ht]

theorem cone {x:sphere (0:E) 1} {t:ℝ} (tp:0<t) :
    Ioo (0:ℝ) 1 • (Subtype.val '' cap x t) =
      {z:E | 0<‖z‖ ∧ ‖z‖<1 ∧ (1-t^2/2)*‖z‖ < ⟪z,(x:E)⟫_ℝ} := by
  ext z
  constructor
  · rintro ⟨r,hr,v,⟨u,hu,rfl⟩,rfl⟩
    have norm : ‖r • (u:E)‖=r := by rw [norm_smul,unit_norm,Real.norm_of_nonneg hr.1.le,mul_one]
    refine ⟨by simpa only [norm] using hr.1,by simpa only [norm] using hr.2,?_⟩
    rw [norm,real_inner_smul_left,mul_comm (1-t^2/2)]
    exact mul_lt_mul_of_pos_left ((chord tp).mp hu) hr.1
  · rintro ⟨zp,z1,angle⟩
    let u:E := ‖z‖⁻¹ • z
    have un : ‖u‖=1 := by unfold u;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr zp.le),inv_mul_cancel₀ zp.ne']
    let v : sphere (0:E) 1 := ⟨u,by simpa [mem_sphere,dist_zero_right] using un⟩
    have eq : ‖z‖ • u=z := by simp [u,smul_smul,zp.ne']
    refine ⟨‖z‖,⟨zp,z1⟩,u,⟨v,?_,rfl⟩,eq⟩
    apply (chord tp).mpr
    change 1-t^2/2<⟪u,(x:E)⟫_ℝ
    unfold u
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (lt_div_iff₀ zp).mpr angle

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem cap_volume {x:sphere (0:E) 1} {t:ℝ} (tp:0<t) :
    (volume : Measure E).toSphere (cap x t) = Module.finrank ℝ E *
    volume {z:E | 0<‖z‖ ∧ ‖z‖<1 ∧ (1-t^2/2)*‖z‖ < ⟪z,(x:E)⟫_ℝ} := by
  have ms : MeasurableSet (cap x t) := (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ ms,cone tp]

theorem total {n:ℕ} (hn:0<n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ=unitSphereArea n := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have half : 0<(n:ℝ)/2 := by positivity
  have ratio : (√Real.pi)^n = Real.pi^((n:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul Real.pi_nonneg]
    congr 1;ring
  rw [Measure.toSphere_real_apply_univ,Measure.real,EuclideanSpace.volume_ball]
  simp only [finrank_euclideanSpace,Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by linarith)).le),
    ratio,Real.Gamma_add_one half.ne']
  unfold unitSphereArea
  field_simp [half.ne',np.ne',(Real.Gamma_pos_of_pos half).ne'] <;> ring

end ConeSurface
