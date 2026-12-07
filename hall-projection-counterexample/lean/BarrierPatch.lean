import PerronClasses
import Mathlib.Topology.Piecewise
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped Topology Classical
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem subOn_affine {D : Set E} {w : E → ℝ} (sub : subOn D w) (a : ℝ) {m : ℝ} (mp : 0<m) :
    subOn D (fun x => a+m*w x) := by
  intro U op c inside g gc gh bd x hx
  let h := fun y => m⁻¹*(g y-a)
  have hc : ContinuousOn h (closure U) := continuousOn_const.mul (gc.sub continuousOn_const)
  have hh : HarmonicOnNhd h U := (gh.sub (harmonicOnNhd_const a)).const_smul (c:=m⁻¹)
  have B (y) (hy : y∈frontier U) : w y≤h y := by
    change w y≤m⁻¹*(g y-a)
    rw [←div_eq_inv_mul,le_div_iff₀ mp]
    linarith [bd y hy]
  have z := sub U op c inside h hc hh B x hx
  change w x≤m⁻¹*(g x-a) at z
  rw [←div_eq_inv_mul,le_div_iff₀ mp] at z
  linarith

def patch (B : Set E) (u : E → ℝ) (x : E) := if x∈B then max 0 (u x) else 0

/-- Extend the positive part of a subsolution by zero where its value is
nonpositive on the seam. Only relatively compact tests in the original domain are used. -/
theorem subOn_patch {D B N : Set E} {w : E → ℝ} (op : IsOpen B) (inside : closure B⊆N)
    (sub : subOn (D∩N) w) (seam : ∀z∈D∩frontier B,w z≤0) : subOn D (patch B w) := by
  classical
  intro U uo uc uD g gc gh bd x hx
  have pos (y) : 0≤patch B w y := by by_cases h : y∈B <;> simp [patch,h]
  have nonneg := (subOn_of_harmonic (D:=D) (harmonicOnNhd_const (0:ℝ))) U uo uc uD g gc gh
    (fun z hz => (pos z).trans (bd z hz))
  by_cases xin : x∈B
  · simp only [patch,if_pos xin,max_le_iff]
    refine ⟨nonneg x hx,?_⟩
    let A := U∩B
    have ao : IsOpen A := uo.inter op
    have aU : closure A⊆closure U := closure_mono inter_subset_left
    have aB : closure A⊆closure B := closure_mono inter_subset_right
    have aD : closure A⊆D∩N := fun z hz => ⟨uD (aU hz),inside (aB hz)⟩
    apply sub A ao (uc.of_isClosed_subset isClosed_closure aU) aD g (gc.mono aU) (gh.mono inter_subset_left) _ x ⟨hx,xin⟩
    intro z hz
    have cl := frontier_subset_closure hz
    have outside : z∉A := by rw [frontier,ao.interior_eq] at hz;exact hz.2
    by_cases zin : z∈B
    · have uedge : z∈frontier U := by rw [frontier,uo.interior_eq];exact ⟨aU cl,fun zU => outside ⟨zU,zin⟩⟩
      exact (le_max_right 0 _).trans (by simpa [patch,zin] using bd z uedge)
    · have be : z∈frontier B := by rw [frontier,op.interior_eq];exact ⟨aB cl,zin⟩
      have zw := seam z ⟨uD (aU cl),be⟩
      by_cases zU : z∈U
      · exact zw.trans (nonneg z zU)
      · have ue : z∈frontier U := by rw [frontier,uo.interior_eq];exact ⟨aU cl,zU⟩
        exact zw.trans ((pos z).trans (bd z ue))
  · simpa [patch,xin] using nonneg x hx
end HallPerron
