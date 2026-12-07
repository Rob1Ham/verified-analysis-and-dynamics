import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Tactic
noncomputable section
open Set Filter Real InnerProductSpace
open scoped Topology Laplacian
namespace HallBrownian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem harmonic_localization {D K : Set E} (op : IsOpen D) (bounded : IsCompact (closure D))
    (kc : IsCompact K) (inc : K⊆D) (u : E → ℝ) (harm : HarmonicOnNhd u D) :
    ∃ v : E → ℝ,ContDiff ℝ 2 v ∧ HasCompactSupport v ∧
      (∀ x∈K,v =ᶠ[𝓝 x] u) ∧ ∀ x∈K,Δ v x=0 := by
  by_cases nonempty : K.Nonempty
  · obtain ⟨h,supp,smooth,ran⟩ := op.exists_contDiff_support_eq (n:=2)
    have pos (x) (hx : x∈D) : 0<h x := by
      have n : h x≠0 := (supp.symm ▸ hx : x∈Function.support h)
      exact (ran (mem_range_self _)).1.lt_of_ne n.symm
    obtain ⟨p,hp,small⟩ := kc.exists_isMinOn nonempty smooth.continuous.continuousOn
    let a := h p
    have ap : 0<a := pos _ (inc hp)
    let χ := fun x => Real.smoothTransition ((4/a)*h x-1)
    have cs : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul smooth).sub contDiff_const)
    have one (x) (hx : x∈K) : χ =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      have l : a/2<h x := (half_lt_self ap).trans_le (small hx)
      filter_upwards [smooth.continuous.continuousAt.eventually_const_lt l] with y hy
      apply Real.smoothTransition.one_of_one_le
      rw [div_mul_eq_mul_div]
      have b : 2≤4*h y/a := (le_div_iff₀ ap).mpr (by linarith)
      linarith
    have zero (x) (hx : x∉D) : χ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      have hzero : h x=0 := by simpa [←supp,Function.mem_support] using hx
      have bound : h x<a/4 := by rw [hzero];positivity
      filter_upwards [smooth.continuous.continuousAt.eventually_lt_const bound] with y hy
      apply Real.smoothTransition.zero_of_nonpos
      rw [div_mul_eq_mul_div]
      have b : 4*h y/a≤1 := (div_le_iff₀ ap).mpr (by linarith)
      linarith
    let v := χ*u
    have v0 (x) (hx : x∉D) : v =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [zero x hx] with y eq;change χ y*u y=0;rw [eq,zero_mul]
    have vc : ContDiff ℝ 2 v := contDiff_iff_contDiffAt.mpr (fun x => by
      by_cases hx : x∈D
      · exact cs.contDiffAt.mul (harm x hx).1
      · exact contDiffAt_const.congr_of_eventuallyEq (v0 x hx))
    have vs : Function.support v⊆D := by
      intro x nx;by_contra outside;exact nx (v0 x outside).self_of_nhds
    have equal (x) (hx : x∈K) : v =ᶠ[𝓝 x] u := by
      filter_upwards [one x hx] with y eq;change χ y*u y=u y;rw [eq,one_mul]
    refine ⟨v,vc,bounded.of_isClosed_subset isClosed_closure (closure_mono vs),equal,?_⟩
    intro x hx
    rw [(laplacian_congr_nhds (equal x hx)).self_of_nhds]
    exact (harm x (inc hx)).2.self_of_nhds
  · have empty := Set.not_nonempty_iff_eq_empty.mp nonempty
    exact ⟨fun _ => 0,contDiff_const,by simp [HasCompactSupport,tsupport,Function.support],by simp [empty],by simp [empty]⟩

end HallBrownian
