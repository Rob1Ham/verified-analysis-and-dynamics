import DirectionTransfer
noncomputable section
open Set MeasureTheory Filter Complex
open scoped ENNReal Topology
namespace PolydiscAngular
open CauchyLp PositiveBidisc
abbrev Axes (d : ℕ) := Fin (d+2)

def numerator {d : ℕ} (j : Axes d → ℕ) : ℕ := ∑ i, if i.val<2 then j i+1 else 0
def denominator {d : ℕ} (j : Axes d → ℕ) : ℕ := ∑ i, (j i+1)

theorem numerator_formula {d : ℕ} (j : Axes d → ℕ) : numerator j = (j 0+1)+(j 1+1) := by
  unfold numerator
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [Fin.val_succ]

theorem denominator_pos {d : ℕ} (j : Axes d → ℕ) : 0<denominator j :=
  Finset.sum_pos (fun i _ => Nat.succ_pos (j i)) Finset.univ_nonempty

theorem numerator_le {d : ℕ} (j : Axes d → ℕ) : numerator j ≤ denominator j := by
  apply Finset.sum_le_sum
  intro i hi
  split_ifs <;> omega

def ratio {d : ℕ} (j : Axes d → ℕ) : ℝ := (numerator j:ℝ)/(denominator j:ℝ)

def slope {d : ℕ} (D q : ℕ) (i : Axes d) : ℤ := (if i.val<2 then (D:ℤ) else 0)-(q:ℤ)
def offset (d D q : ℕ) : ℤ := ∑ i : Axes d, slope D q i

theorem index_threshold {d : ℕ} (D q : ℕ) (j : Axes d → ℕ) :
    (0 ≤ index (offset d D q) (slope D q) (fun i => (j i:ℤ))) ↔
      q*denominator j ≤ D*numerator j := by
  have eq : index (offset d D q) (slope D q) (fun i => (j i:ℤ)) =
      (D:ℤ)*(numerator j:ℤ) - (q:ℤ)*(denominator j:ℤ) := by
    unfold index offset numerator denominator
    push_cast
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold slope
    by_cases h : i.val<2 <;> simp [h] <;> ring
  rw [eq,sub_nonneg]
  exact_mod_cast Iff.rfl

private theorem count_prefix (D L : ℕ) (le : L≤D) :
    ((Finset.range D).filter (fun q => q<L)).card = L := by
  have eq : (Finset.range D).filter (fun q => q<L) = Finset.range L := by
    ext q; simp only [Finset.mem_filter,Finset.mem_range];omega
  rw [eq,Finset.card_range]

/-- Every finite spectrum has a common denominator; averaging this many threshold
projections realizes each rational weight exactly, including equality faces. -/
theorem ratio_as_average {ι : Type*} [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (j : ι → Axes n → ℕ) :
    ∃ D : ℕ, 0<D ∧ ∀ i∈s,
      (∑ q∈Finset.range D,
        if 0 ≤ index (offset n D (q+1)) (slope D (q+1)) (fun k => (j i k:ℤ)) then (1:ℝ) else 0)
          = (D:ℝ)*ratio (j i) := by
  let D := ∏ i∈s, denominator (j i)
  have dp : 0 < D := Finset.prod_pos (fun i _ => denominator_pos (j i))
  refine ⟨D,dp,?_⟩
  intro i hi
  obtain ⟨h,dh⟩ : denominator (j i) ∣ D := Finset.dvd_prod_of_mem _ hi
  let L := numerator (j i)*h
  have le : L≤D := dh ▸ Nat.mul_le_mul_right h (numerator_le (j i))
  have sel (q:ℕ) : (0 ≤ index (offset n D (q+1)) (slope D (q+1)) (fun k => (j i k:ℤ))) ↔ q<L := by
    rw [index_threshold,dh]
    change _ ↔ q<numerator (j i)*h
    rw [show denominator (j i)*h*numerator (j i)=(numerator (j i)*h)*denominator (j i) by ring,
      Nat.mul_le_mul_right_iff (denominator_pos (j i))]
    omega
  simp only [sel,Finset.sum_boole]
  rw [count_prefix D L le]
  have nz : (denominator (j i):ℝ)≠0 := by exact_mod_cast (denominator_pos (j i)).ne'
  unfold ratio L
  rw [dh]
  push_cast
  field_simp

end PolydiscAngular
