import SmoothLocalization
import ExhaustLimit
noncomputable section
open Set Filter
open scoped Topology
namespace HallBrownian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem domain_compacts {D : Set E} (op : IsOpen D) (bounded : IsCompact (closure D)) (start : (0:E)∈D) :
    ∃ K : ℕ → Set E,(∀ n,IsCompact (K n) ∧ 0∈K n ∧ K n⊆D) ∧ Monotone K ∧
      ∀ F : Set E,IsCompact F → F⊆D → ∃ n,F⊆K n := by
  obtain ⟨h,supp,smooth,ran⟩ := op.exists_contDiff_support_eq (n:=0)
  let K := fun n : ℕ => insert (0:E) {x | 1/(n+1:ℝ)≤h x}
  have pos (x) (hx : x∈D) : 0<h x := by
    have n : h x≠0 := (supp.symm ▸ hx : x∈Function.support h)
    exact (ran (mem_range_self _)).1.lt_of_ne n.symm
  have incl (n) : K n⊆D := by
    rintro x (rfl|inSet)
    · exact start
    · have high : 0<h x := lt_of_lt_of_le (by positivity : 0<(1:ℝ)/(n+1)) inSet
      rw [←supp];exact high.ne'
  refine ⟨K,?_,?_,?_⟩
  · intro n
    refine ⟨bounded.of_isClosed_subset (isClosed_singleton.union (isClosed_le continuous_const smooth.continuous)) ((incl n).trans subset_closure),Or.inl rfl,incl n⟩
  · rintro m n mn x (rfl|high)
    · exact Or.inl rfl
    · apply Or.inr
      change 1/(n+1:ℝ)≤h x
      exact (one_div_le_one_div_of_le (by positivity : 0<(m+1:ℝ)) (by exact_mod_cast Nat.succ_le_succ mn)).trans high
  · intro F fc fd
    by_cases nonempty : F.Nonempty
    · obtain ⟨x,hx,min⟩ := fc.exists_isMinOn nonempty smooth.continuous.continuousOn
      have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const (pos x (fd hx))
      obtain ⟨n,small⟩ := lim.exists
      exact ⟨n,fun y hy => Or.inr (small.le.trans (min hy))⟩
    · refine ⟨0,?_⟩;rw [not_nonempty_iff_eq_empty.mp nonempty];exact empty_subset _

end HallBrownian
