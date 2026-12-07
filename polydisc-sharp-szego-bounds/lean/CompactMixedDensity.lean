import FaceMixedMoments
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
noncomputable section
open Set MeasureTheory Filter Complex Function Metric Topology Submodule Algebra
open scoped ENNReal ComplexConjugate
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel
variable {n:ℕ}
abbrev K (n:ℕ) := closedBall (0:Fin n→ℂ) 1
abbrev Pair (n:ℕ) := J n × J n

def mixedC (v:Pair n):C(K n,ℂ) where
  toFun z:=mixed v.1 v.2 z
  continuous_toFun:=by
    have mon(k:J n):Continuous (fun z:K n=>monomial k z.val):=
      continuous_finsetProd _ fun i _=>((continuous_apply i).comp continuous_subtype_val).pow _
    exact (mon _).mul (continuous_conj.comp (mon _))

theorem conjugate_mixed (v:Pair n) : star (mixedC v)=mixedC (v.2,v.1) := by
  ext z
  simp [mixedC,mixed,mul_comm]

theorem unit_mixed :mixedC (0:Pair n)=1 := by
  ext z
  simp [mixedC,mixed,monomial]

theorem multiply_mixed (v w:Pair n):mixedC (v+w)=mixedC v*mixedC w := by
  ext z
  simp [mixedC,mixed,monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib,map_mul]
  ring

def mixedAlgebra (n:ℕ):StarSubalgebra ℂ C(K n,ℂ) where
  toSubalgebra:=Algebra.adjoin ℂ (range mixedC)
  star_mem':=by
    change Algebra.adjoin ℂ (range mixedC) ≤ star (Algebra.adjoin ℂ (range mixedC))
    apply adjoin_le
    rintro _ ⟨v,rfl⟩
    apply subset_adjoin
    exact ⟨(v.2,v.1),(conjugate_mixed v).symm⟩

theorem mixed_algebra_span :
    (mixedAlgebra n).toSubalgebra.toSubmodule=span ℂ (range mixedC) := by
  apply adjoin_eq_span_of_subset
  refine .trans (fun x=>Submonoid.closure_induction (fun _=>id) ⟨0,unit_mixed⟩ ?_) subset_span
  rintro _ _ _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
  exact ⟨v+w,multiply_mixed v w⟩

theorem single_coordinate (l:Fin n)(z:K n):mixedC ((Pi.single l 1,0):J n×J n) z=z.val l := by
  classical
  simp only [mixedC,mixed,ContinuousMap.coe_mk,monomial,Pi.zero_apply,pow_zero,Finset.prod_const_one,map_one,mul_one]
  rw [Finset.prod_eq_single l]
  · simp
  · intro k _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem compact_mixed_density :
    (span ℂ (range (mixedC (n:=n)))).topologicalClosure=⊤ := by
  have sep:(mixedAlgebra n).SeparatesPoints := by
    intro x y xy
    have nxy:x.val≠y.val:=fun h=>xy (Subtype.ext h)
    obtain ⟨l,hl⟩:=Function.ne_iff.mp nxy
    refine ⟨_,⟨mixedC ((Pi.single l 1,0):J n×J n),subset_adjoin ⟨_,rfl⟩,rfl⟩,?_⟩
    exact (single_coordinate l x).trans_ne (hl.trans_eq (single_coordinate l y).symm)
  rw [←mixed_algebra_span]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep)

theorem surface_in_compact (n:ℕ):∀ᵐ z∂surface n,z∈(K n:Set (Fin n→ℂ)) := by
  filter_upwards [surface_support n] with z hz
  exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hz)

end PolydiscSurface
