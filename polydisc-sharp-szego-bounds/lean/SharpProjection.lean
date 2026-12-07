import SzegoSection
import PairIntegral
import PositiveDensity

/-!
# Step (i): the Szegő projection of the test density is the reproducing kernel

`testDensity r` is the Poisson kernel at `r` in the first variable times the normalized
indicator of the disc `|ζ₂ - r| < (1-r)/2` in the second, supported on the first face
`∂D × D` (it is `PositiveDensity.density r` read on `Fin 2 → ℂ`).  Its orthogonal projection on
the Hardy space of the full boundary is the reproducing kernel at the point `(r,r)`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace BidiscSharp
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardyFaces

/-- The interior point `w = (r,r)`. -/
def corner (r:ℝ) : V 2 := fun _=>(r:ℂ)

theorem corner_inside {r:ℝ} (hr:0≤r) (hr1:r<1) (i:Fin 2) : ‖corner r i‖<1 := by
  rw [corner,Complex.norm_real,Real.norm_of_nonneg hr];exact hr1

/-- The test density `f_w`, `w=(r,r)`, as a function on `Fin 2 → ℂ`. -/
def testDensity (r:ℝ) (z:V 2) : ℂ := PositiveDensity.density r (coords z)

theorem test_mem {r:ℝ} (hr:0≤r) (hr1:r<1) : MemLp (testDensity r) 2 (surface 2) :=
  (PositiveDensity.in_L2 hr hr1).comp_measurePreserving two_surface

/-- The class of the test density in `L²(σ)`. -/
def datum (r:ℝ) (hr:0≤r) (hr1:r<1) : L2 2 := (test_mem hr hr1).toLp _

theorem datum_ae {r:ℝ} (hr:0≤r) (hr1:r<1) :
    (datum r hr hr1:V 2→ℂ)=ᵐ[surface 2] testDensity r := MemLp.coeFn_toLp _

/-- The reproducing kernel of `H²(∂D²)` at `(r,r)`, as an element of `L²(σ)`. -/
def kernelSection (r:ℝ) (hr:0≤r) (hr1:r<1) : L2 2 :=
  reprKernel (show 0<2 by decide) (corner_inside hr hr1)

theorem datum_moment {r:ℝ} (hr:0≤r) (hr1:r<1) (j:Fin 2→ℕ) :
    ⟪mode j,datum r hr hr1⟫_ℂ=(r:ℂ)^(j 0+j 1) := by
  have h : ⟪datum r hr hr1,mode j⟫_ℂ=(r:ℂ)^(j 0+j 1) := by
    rw [MeasureTheory.L2.inner_def,←PositiveDensity.moments hr hr1 (j 0) (j 1),
      ←two_surface.integral_comp']
    apply integral_congr_ae
    filter_upwards [mode_ae j,datum_ae hr hr1] with z hm hd
    rw [hm,hd]
    simp [testDensity,PositiveDensity.paired,PositiveDensity.density,multi,coords,
      RCLike.inner_apply,Fin.prod_univ_two,mul_comm]
  rw [←inner_conj_symm,h,map_pow,conj_ofReal]

theorem kernel_moment {r:ℝ} (hr:0≤r) (hr1:r<1) (j:Fin 2→ℕ) :
    ⟪mode j,kernelSection r hr hr1⟫_ℂ=(r:ℂ)^(j 0+j 1) := by
  have h : ⟪kernelSection r hr hr1,mode j⟫_ℂ=(r:ℂ)^(j 0+j 1) := by
    rw [kernelSection,evaluation]
    refine (integral_congr_ae ?_).trans
      ((reproduces (show 0<2 by decide) (corner_inside hr hr1) j).trans ?_)
    · filter_upwards [mode_ae j] with v hv
      rw [hv]
      rfl
    · simp [monomial,corner,Fin.prod_univ_two,pow_add]
  rw [←inner_conj_symm,h,map_pow,conj_ofReal]

/-- **Step 2 of the proof.**  `S f_w = k_w`: the orthogonal projection of the test density onto
the Hardy space is the reproducing kernel at `w=(r,r)`. -/
theorem projection_eq_kernel {r:ℝ} (hr:0≤r) (hr1:r<1) :
    (hardy 2).starProjection (datum r hr hr1)=kernelSection r hr hr1 := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (kernel_hardy _ _)
  let d:=datum r hr hr1-kernelSection r hr hr1
  have sub : hardy 2 ≤ (ℂ ∙ d)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪mode j,datum r hr hr1-kernelSection r hr hr1⟫_ℂ=0
    rw [inner_sub_right,datum_moment,kernel_moment,sub_self]
  exact fun w hw=>Submodule.mem_orthogonal_singleton_iff_inner_right.mp (sub hw)

/-- Almost everywhere on the boundary the kernel section is the conjugate of the closed-form
bidisc kernel `S(x,y)` (Diaz 1986; cf. Knopf 1989, Lemma 3.2) at `x = r·conj z₁`, `y = r·conj z₂`. -/
theorem kernel_section_ae {r:ℝ} (hr:0≤r) (hr1:r<1) :
    ∀ᵐ v ∂surface 2,(kernelSection r hr hr1) v=
      conj (BidiscKernel.kernel ((r:ℂ)*conj (v 0)) ((r:ℂ)*conj (v 1))) := by
  filter_upwards [repr_ae (show 0<2 by decide) (corner_inside hr hr1),surface_support 2] with v hv hb
  have b (i:Fin 2) : ‖corner r i*conj (v i)‖<1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans_lt (corner_inside hr hr1 i)
  rw [kernelSection,hv,OriginalFace.kernel_as_pair (b 0) (b 1)]
  rfl

/-- `S f_w = k_w` with the bidisc kernel written in closed form. -/
theorem projection_ae {r:ℝ} (hr:0≤r) (hr1:r<1) :
    ∀ᵐ v ∂surface 2,((hardy 2).starProjection (datum r hr hr1)) v=
      conj (BidiscKernel.kernel ((r:ℂ)*conj (v 0)) ((r:ℂ)*conj (v 1))) := by
  rw [projection_eq_kernel hr hr1]
  exact kernel_section_ae hr hr1

end BidiscSharp
