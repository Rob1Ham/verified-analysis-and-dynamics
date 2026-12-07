import PerronLift
import Mathlib.Topology.Piecewise
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped Topology
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem lift_continuous {B K : Set E} {u h : E → ℝ} (uc : ContinuousOn u K) (hc : ContinuousOn h (closure B))
    (same : EqOn u h (frontier B)) : ContinuousOn (lift B u h) K := by
  classical
  exact ContinuousOn.if (fun x hx => (same hx.2).symm) (hc.mono inter_subset_right) (uc.mono inter_subset_left)

/-- A continuous harmonic replacement stays between zero and one. -/
theorem lift_unit_range {B : Set E} {u h : E → ℝ} (op : IsOpen B) (c : IsCompact (closure B))
    (hc : ContinuousOn h (closure B)) (harm : HarmonicOnNhd h B)
    (front : ∀ x∈frontier B,u x∈Icc 0 1) (eq : EqOn u h (frontier B)) :
    ∀ x∈closure B,h x∈Icc 0 1 := by
  intro x hx
  by_cases inner : x∈B
  · have hh := HallPoisson.weak_maximum op c (hc.sub (continuousOn_const (c:=(1:ℝ)))) (harm.sub (harmonicOnNhd_const 1))
      (fun z hz => sub_nonpos.mpr ((eq hz).symm ▸ (front z hz).2)) x inner
    have ll := HallPoisson.weak_maximum op c hc.neg harm.neg (fun z hz => by
      change -h z≤0;rw [←eq hz];exact neg_nonpos.mpr (front z hz).1) x inner
    exact ⟨neg_nonpos.mp ll,sub_nonpos.mp hh⟩
  · have edge : x∈frontier B := by rw [frontier,op.interior_eq];exact ⟨hx,inner⟩
    rw [←eq edge];exact front x edge

end HallPerron
