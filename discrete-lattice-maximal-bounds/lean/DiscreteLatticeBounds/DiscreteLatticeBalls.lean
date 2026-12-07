/-
# Discrete Lattice Balls, Obstacle Partial Balayage, and Weak-Type `(1, 1)` Bounds on `ℤ^d`

This module formalizes:
1. **Discrete Laplacian, Obstacle Partial Balayage, Parabolic Barrier, & Boundary-Flux Absorption:**
   Exact discrete quadratic identity `Δ_{ℤ^d}(∑_j (w_j - z_j)²)(y) = 2d`, discrete subharmonic
   maximum and superharmonic minimum principles on finite `Ω ⊂ ℤ^d`, obstacle KKT active-set mass
   bound `κ |Ω| ≤ ∑ ν`, exact spatial & parabolic barriers (`0 ≤ P_t u z ≤ κ t` and discrete
   ergodic average `∈ [-κ, 0]` on `Ω^c`), strict negativity of the exterior boundary-flux error
   under naive zero extension, exact global PDE restoration with zero-`2d`-loss `ℓ^∞` bound
   `(j + 1)^{-1/2} κ`, and super-exponential divergence of the continuous Riesz majorant along
   `v_d = ⌈d^{3/4}⌉₊ e_1`.
2. **Discrete Euclidean Balls, Unit-Cube Volume Sandwich, & `2^m` Cardinality-Doubling Strong `(ℓ¹, ℓ¹)` Bound:**
   Outer and inner Euclidean unit-cube volume comparisons around `B_k^d = {z ∈ ℤ^d : ∑_j z_j² ≤ k}`,
   full Stirling sandwich for `ω_d` across all `k ≥ d³`, and the Jacobi-theta-free `2^m`
   cardinality-doubling strong `(ℓ¹, ℓ¹)` bound at general cutoff `K_cut` (with explicit
   `O(d log(1 + d))` bucket counts at `K_cut = d²` and `K_cut = d³`, plus `O(log(1 + d))` strong
   `(ℓ¹, ℓ¹)` bound on small dyadic scales `(2^m)² ≤ d³`).
3. **Bessel Heat Domination Algebra, Mesoscopic Corner Factorization, & Weak-`(1, 1)` Synthesis:**
   Unconditional `k = 1` Bessel domination bound `< e` (`|B_1^d| = 2d + 1`), mesoscopic corner
   factorization `p_t^{ℤ^d}(1, …, 1) = q_t(1)^d`, macroscopic Bessel-ratio exponential sum bound
   `1 + u + u² / 2 + v ≤ exp(u + v)`, and synthesis of `O(√d log(1 + d))` dyadic and `O(d log(1 + d))`
   full-radius discrete Euclidean ball weak-`(1, 1)` bounds.

## References
* L. Levine & Y. Peres, *Potential Anal.* **30** (2009), 1–27.
* D. Spector & C. B. Stockdale, `arXiv:2609.05377v2` (2026), `Theorems 1.1–1.2, Lemma 3.3`.
* J. Niksiński, `arXiv:2608.17302v1` (2026), `Lemma 8.1, p. 37` (`2^m` cardinality doubling; `1`-symmetric convex bodies on `ℓ^p`, `p > 1`).
* M. Hormozi, J. Niksiński, & B. Wróbel, `arXiv:2609.10763v1` (2026), `Theorems 1–2, Lemma 14`.
-/
import DiscreteLatticeBounds.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi

open Set MeasureTheory Real Filter Topology
open scoped ENNReal BigOperators

namespace DiscreteLatticeBounds

/-! ## 1. Discrete Laplacian, Obstacle Balayage Identities, Parabolic Barrier, & Boundary-Flux Absorption & Axis-Jump Riesz Divergence -/

/-- Unnormalized graph Laplacian on `ℤ^d` (`Fin d → ℤ`):
`(Δ_{ℤ^d} u)(x) = ∑_{j=1}^d (u(x + e_j) + u(x - e_j) - 2 u(x))`. -/
def discreteLaplacian {d : ℕ} (u : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, (u (Function.update x j (x j + 1)) + u (Function.update x j (x j - 1)) - 2 * u x)

@[simp]
theorem discreteLaplacian_const {d : ℕ} (c : ℝ) (x : Fin d → ℤ) :
    discreteLaplacian (fun _ => c) x = 0 := by
  unfold discreteLaplacian
  refine Finset.sum_eq_zero (fun _ _ => ?_)
  ring

@[simp]
theorem discreteLaplacian_zero {d : ℕ} (x : Fin d → ℤ) :
    discreteLaplacian (0 : (Fin d → ℤ) → ℝ) x = 0 :=
  discreteLaplacian_const 0 x

theorem discreteLaplacian_add {d : ℕ} (u v : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteLaplacian (fun w => u w + v w) x = discreteLaplacian u x + discreteLaplacian v x := by
  unfold discreteLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

theorem discreteLaplacian_sub {d : ℕ} (u v : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteLaplacian (fun w => u w - v w) x = discreteLaplacian u x - discreteLaplacian v x := by
  unfold discreteLaplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

theorem discreteLaplacian_smul {d : ℕ} (c : ℝ) (u : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteLaplacian (fun w => c * u w) x = c * discreteLaplacian u x := by
  unfold discreteLaplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

theorem discreteLaplacian_neg {d : ℕ} (u : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteLaplacian (fun w => -u w) x = -discreteLaplacian u x := by
  simpa using discreteLaplacian_smul (-1) u x

/-- Exact discrete quadratic identity :
for every center `z ∈ ℤ^d` and every point `y ∈ ℤ^d`,
`Δ_{ℤ^d}(w ↦ ∑_{j=1}^d (w_j - z_j)²)(y) = 2d` identically. -/
theorem discreteLaplacian_quad_eq_two_mul_dim {d : ℕ} (z y : Fin d → ℤ) :
    discreteLaplacian (fun w => ∑ i : Fin d, ((w i - z i : ℝ)) ^ 2) y = 2 * (d : ℝ) := by
  unfold discreteLaplacian
  have hcoord : ∀ j : Fin d,
      (∑ i : Fin d, (((Function.update y j (y j + 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2) +
        (∑ i : Fin d, (((Function.update y j (y j - 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2) -
        2 * (∑ i : Fin d, ((y i : ℝ) - (z i : ℝ)) ^ 2) = 2 := by
    intro j
    have hrew :
        (∑ i : Fin d, (((Function.update y j (y j + 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2) +
          (∑ i : Fin d, (((Function.update y j (y j - 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2) -
          2 * (∑ i : Fin d, ((y i : ℝ) - (z i : ℝ)) ^ 2) =
        ∑ i : Fin d,
          ((((Function.update y j (y j + 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2 +
            (((Function.update y j (y j - 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2 -
            2 * ((y i : ℝ) - (z i : ℝ)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hrew]
    have hite : ∀ i : Fin d,
        (((Function.update y j (y j + 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2 +
          (((Function.update y j (y j - 1) i : ℤ) : ℝ) - (z i : ℝ)) ^ 2 -
          2 * ((y i : ℝ) - (z i : ℝ)) ^ 2 = if i = j then (2 : ℝ) else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_one]
        ring
      · simp only [Function.update_of_ne hij, hij, ↓reduceIte]
        ring
    simp_rw [hite]
    simp
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Unit-step lattice neighbors `{x ± e_j : j ∈ Fin d}` of `x ∈ ℤ^d`. -/
def latticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun j : Fin d => Function.update x j (x j + 1)) ∪
    Finset.univ.image (fun j : Fin d => Function.update x j (x j - 1))

private lemma sum_inter_add_sum_sdiff {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s t : Finset α) (f : α → β) :
    (∑ x ∈ s ∩ t, f x) + (∑ x ∈ s \ t, f x) = ∑ x ∈ s, f x := by
  have hdisj : Disjoint (s ∩ t) (s \ t) :=
    Finset.disjoint_left.mpr (fun x hx₁ hx₂ =>
      (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).2)
  have hu : s ∩ t ∪ s \ t = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_union hdisj, hu]

private lemma update_add_one_injective {d : ℕ} (x : Fin d → ℤ) :
    Function.Injective (fun j : Fin d => Function.update x j (x j + 1)) := by
  intro j₁ j₂ h
  by_contra hne
  have h1 := congr_fun h j₁
  simp only [Function.update_self, Function.update_of_ne hne] at h1
  omega

private lemma update_sub_one_injective {d : ℕ} (x : Fin d → ℤ) :
    Function.Injective (fun j : Fin d => Function.update x j (x j - 1)) := by
  intro j₁ j₂ h
  by_contra hne
  have h1 := congr_fun h j₁
  simp only [Function.update_self, Function.update_of_ne hne] at h1
  omega

private lemma disjoint_update_add_sub {d : ℕ} (x : Fin d → ℤ) :
    Disjoint (Finset.univ.image (fun j : Fin d => Function.update x j (x j + 1)))
      (Finset.univ.image (fun j : Fin d => Function.update x j (x j - 1))) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy₁ hy₂
  rcases hy₁ with ⟨j₁, rfl⟩
  rcases hy₂ with ⟨j₂, h⟩
  have h1 := congr_fun h j₁
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [Function.update_self] at h1
    omega
  · simp only [Function.update_self, Function.update_of_ne hj] at h1
    omega

theorem mem_latticeNeighbors_iff {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ latticeNeighbors x ↔
      ∃ j : Fin d, y = Function.update x j (x j + 1) ∨ y = Function.update x j (x j - 1) := by
  simp only [latticeNeighbors, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨j, Or.inl hj.symm⟩
    · exact ⟨j, Or.inr hj.symm⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

theorem mem_latticeNeighbors_symm {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ latticeNeighbors x ↔ x ∈ latticeNeighbors y := by
  rw [mem_latticeNeighbors_iff, mem_latticeNeighbors_iff]
  constructor <;> rintro ⟨j, rfl | rfl⟩
  · refine ⟨j, Or.inr ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · refine ⟨j, Or.inl ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · refine ⟨j, Or.inr ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · refine ⟨j, Or.inl ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem self_notMem_latticeNeighbors {d : ℕ} (x : Fin d → ℤ) : x ∉ latticeNeighbors x := by
  rw [mem_latticeNeighbors_iff]
  rintro ⟨j, h | h⟩
  · have hj := congr_fun h j
    simp only [Function.update_self] at hj
    omega
  · have hj := congr_fun h j
    simp only [Function.update_self] at hj
    omega

theorem card_latticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (latticeNeighbors x).card = 2 * d := by
  unfold latticeNeighbors
  rw [Finset.card_union_of_disjoint (disjoint_update_add_sub x),
    Finset.card_image_of_injective _ (update_add_one_injective x),
    Finset.card_image_of_injective _ (update_sub_one_injective x),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem sum_latticeNeighbors {d : ℕ} (v : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (∑ y ∈ latticeNeighbors x, v y) =
      ∑ j : Fin d, (v (Function.update x j (x j + 1)) + v (Function.update x j (x j - 1))) := by
  unfold latticeNeighbors
  rw [Finset.sum_union (disjoint_update_add_sub x),
    Finset.sum_image (fun _ _ _ _ h => update_add_one_injective x h),
    Finset.sum_image (fun _ _ _ _ h => update_sub_one_injective x h),
    Finset.sum_add_distrib]

theorem discreteLaplacian_eq_sum_neighbors {d : ℕ} (v : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteLaplacian v x = (∑ y ∈ latticeNeighbors x, v y) - 2 * (d : ℝ) * v x := by
  unfold discreteLaplacian
  rw [sum_latticeNeighbors]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### 1.1. Discrete Maximum Principles, Obstacle KKT Identities, & Parabolic Barrier -/

/-- Discrete Subharmonic Maximum Principle on a finite set `Ω ⊂ ℤ^d` (`d ≥ 1`):
if `w ≤ 0` outside `Ω` and `0 ≤ Δ_{ℤ^d} w` on `Ω`, then `w ≤ 0` everywhere on `ℤ^d`. -/
theorem discrete_subharmonic_max_principle {d : ℕ} (hd : 1 ≤ d) (Ω : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ) (h_ext : ∀ x ∉ Ω, w x ≤ 0)
    (h_sub : ∀ y ∈ Ω, 0 ≤ discreteLaplacian w y) (y : Fin d → ℤ) :
    w y ≤ 0 := by
  by_contra hy_pos
  replace hy_pos : 0 < w y := not_le.mp hy_pos
  have hy_mem : y ∈ Ω := by
    by_contra hny
    linarith [h_ext y hny]
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := Ω.exists_max_image w ⟨y, hy_mem⟩
  set M := w y₀
  have hM_pos : 0 < M := lt_of_lt_of_le hy_pos (hy₀_max y hy_mem)
  have hw_le_M : ∀ z : Fin d → ℤ, w z ≤ M := by
    intro z
    by_cases hz : z ∈ Ω
    · exact hy₀_max z hz
    · exact le_trans (h_ext z hz) hM_pos.le
  let S := Ω.filter (fun z => w z = M)
  have hy₀_S : y₀ ∈ S := Finset.mem_filter.mpr ⟨hy₀_mem, rfl⟩
  let j₀ : Fin d := ⟨0, hd⟩
  obtain ⟨ystar, hystar_S, hystar_max⟩ := S.exists_max_image (fun z => z j₀) ⟨y₀, hy₀_S⟩
  have hystar_mem : ystar ∈ Ω := (Finset.mem_filter.mp hystar_S).1
  have hystar_val : w ystar = M := (Finset.mem_filter.mp hystar_S).2
  let ynext := Function.update ystar j₀ (ystar j₀ + 1)
  have hynext_not_S : ynext ∉ S := by
    intro hmem
    have hle := hystar_max ynext hmem
    simp only [ynext, Function.update_self] at hle
    omega
  have hynext_lt : w ynext < M := by
    rcases lt_or_eq_of_le (hw_le_M ynext) with hlt | heq
    · exact hlt
    · exfalso
      have hynext_Ω : ynext ∈ Ω := by
        by_contra hny
        linarith [h_ext ynext hny, heq]
      exact hynext_not_S (Finset.mem_filter.mpr ⟨hynext_Ω, heq⟩)
  have hterm_le : ∀ j : Fin d,
      w (Function.update ystar j (ystar j + 1)) + w (Function.update ystar j (ystar j - 1)) -
        2 * w ystar ≤ 0 := by
    intro j
    linarith [hw_le_M (Function.update ystar j (ystar j + 1)),
      hw_le_M (Function.update ystar j (ystar j - 1)), hystar_val]
  have hterm_lt :
      w (Function.update ystar j₀ (ystar j₀ + 1)) + w (Function.update ystar j₀ (ystar j₀ - 1)) -
        2 * w ystar < 0 := by
    change w ynext + w (Function.update ystar j₀ (ystar j₀ - 1)) - 2 * w ystar < 0
    linarith [hynext_lt, hw_le_M (Function.update ystar j₀ (ystar j₀ - 1)), hystar_val]
  have hlap_lt : discreteLaplacian w ystar < 0 := by
    unfold discreteLaplacian
    calc ∑ j : Fin d,
          (w (Function.update ystar j (ystar j + 1)) + w (Function.update ystar j (ystar j - 1)) -
            2 * w ystar)
        < ∑ _ : Fin d, (0 : ℝ) :=
          Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩
      _ = 0 := Finset.sum_const_zero
  linarith [h_sub ystar hystar_mem]

/-- Discrete Superharmonic Minimum Principle on finite `Ω ⊂ ℤ^d` (`d ≥ 1`):
if `0 ≤ w` outside `Ω` and `Δ_{ℤ^d} w ≤ 0` on `Ω`, then `0 ≤ w` everywhere on `ℤ^d`. -/
theorem discrete_superharmonic_min_principle {d : ℕ} (hd : 1 ≤ d) (Ω : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ) (h_ext : ∀ x ∉ Ω, 0 ≤ w x)
    (h_sup : ∀ y ∈ Ω, discreteLaplacian w y ≤ 0) (y : Fin d → ℤ) :
    0 ≤ w y := by
  have h := discrete_subharmonic_max_principle hd Ω (fun z => -w z)
    (fun x hx => by linarith [h_ext x hx])
    (fun z hz => by rw [discreteLaplacian_neg]; linarith [h_sup z hz]) y
  linarith

/-- Spatial Quadratic Barrier on a source-free / subharmonic region `S ⊂ ℤ^d`:
if `d ≥ 1`, `0 ≤ κ`, `u ≤ 0` outside `S` (or `u x ≤ (κ / (2d)) |x - z|²`), and `κ ≤ Δ_{ℤ^d} u`
on `S`, then `u(y) ≤ (κ / (2d)) ∑_{j=1}^d (y_j - z_j)²` for all `y ∈ ℤ^d`. -/
theorem discrete_spatial_quadratic_barrier {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d → ℤ))
    {κ : ℝ} (hκ : 0 ≤ κ) (u : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ)
    (h_ext : ∀ x ∉ S, u x ≤ (κ / (2 * (d : ℝ))) * ∑ j : Fin d, ((x j - z j : ℝ)) ^ 2)
    (h_lap : ∀ y ∈ S, κ ≤ discreteLaplacian u y) (y : Fin d → ℤ) :
    u y ≤ (κ / (2 * (d : ℝ))) * ∑ j : Fin d, ((y j - z j : ℝ)) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have _ := hκ
  let w : (Fin d → ℤ) → ℝ :=
    fun x => u x - (κ / (2 * (d : ℝ))) * ∑ j : Fin d, ((x j - z j : ℝ)) ^ 2
  have hw_ext : ∀ x ∉ S, w x ≤ 0 := fun x hx => sub_nonpos.mpr (h_ext x hx)
  have hw_sub : ∀ x ∈ S, 0 ≤ discreteLaplacian w x := by
    intro x hx
    change 0 ≤ discreteLaplacian
      (fun v => u v - (κ / (2 * (d : ℝ))) * ∑ j : Fin d, ((v j - z j : ℝ)) ^ 2) x
    rw [discreteLaplacian_sub, discreteLaplacian_smul, discreteLaplacian_quad_eq_two_mul_dim]
    have hcancel : (κ / (2 * (d : ℝ))) * (2 * (d : ℝ)) = κ := by field_simp [hd0.ne']
    linarith [h_lap x hx, hcancel]
  have hle := discrete_subharmonic_max_principle hd S w hw_ext hw_sub y
  exact sub_nonpos.mp hle

/-- Source-free active-component exclusion :
a finite set `C ⊂ ℤ^d` (`d ≥ 1`) with `u > 0` on `C`, `u ≤ 0` outside `C`, and `Δ_{ℤ^d} u ≥ κ > 0`
on `C` (i.e. `(-Δ u) + κ = 0`, disjoint from `supp(ν)`) must be empty (`C = ∅`). -/
theorem discrete_no_source_free_component {d : ℕ} (hd : 1 ≤ d) (C : Finset (Fin d → ℤ))
    {κ : ℝ} (hκ : 0 < κ) (u : (Fin d → ℤ) → ℝ)
    (h_pos : ∀ y ∈ C, 0 < u y) (h_ext : ∀ x ∉ C, u x ≤ 0)
    (h_lap : ∀ y ∈ C, κ ≤ discreteLaplacian u y) :
    C = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  have hle := discrete_subharmonic_max_principle hd C u h_ext
    (fun z hz => le_trans hκ.le (h_lap z hz)) y
  linarith [h_pos y hy]

/-- Divisible-sandpile KKT active-set mass bound :
for any finite box `Q ⊂ ℤ^d`, active subset `Ω ⊆ Q`, `u ≥ 0` vanishing outside `Q`, and
`μ = ν + Δ_{ℤ^d} u` satisfying `μ ≥ 0` on `Q` and `μ = κ` on `Ω`, one has `κ |Ω| ≤ ∑_{x ∈ Q} ν(x)`. -/
theorem discrete_obstacle_active_card_le {d : ℕ} (Q Ω : Finset (Fin d → ℤ)) (hΩQ : Ω ⊆ Q)
    {κ : ℝ} (u ν : (Fin d → ℤ) → ℝ) (hu_nn : ∀ x, 0 ≤ u x) (hu_ext : ∀ x ∉ Q, u x = 0)
    (hμ_nn : ∀ x ∈ Q, 0 ≤ ν x + discreteLaplacian u x)
    (hμ_act : ∀ x ∈ Ω, ν x + discreteLaplacian u x = κ) :
    κ * (Ω.card : ℝ) ≤ ∑ x ∈ Q, ν x := by
  have hlap_nonpos : (∑ x ∈ Q, discreteLaplacian u x) ≤ 0 := by
    simp_rw [discreteLaplacian_eq_sum_neighbors, Finset.sum_sub_distrib]
    refine sub_nonpos.mpr ?_
    have hrestrict :
        (∑ x ∈ Q, ∑ y ∈ latticeNeighbors x, u y) =
          ∑ x ∈ Q, ∑ y ∈ latticeNeighbors x ∩ Q, u y := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← sum_inter_add_sum_sdiff (latticeNeighbors x) Q u]
      have hdiff : (∑ y ∈ latticeNeighbors x \ Q, u y) = 0 :=
        Finset.sum_eq_zero (fun y hy => hu_ext y (Finset.mem_sdiff.mp hy).2)
      linarith
    have hswap :
        (∑ x ∈ Q, ∑ y ∈ latticeNeighbors x ∩ Q, u y) =
          ∑ y ∈ Q, ∑ _x ∈ latticeNeighbors y ∩ Q, u y := by
      have hlhs :
          (∑ x ∈ Q, ∑ y ∈ latticeNeighbors x ∩ Q, u y) =
            ∑ x ∈ Q, ∑ y ∈ Q, if y ∈ latticeNeighbors x then u y else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_filter, Finset.inter_comm]
        rfl
      have hrhs :
          (∑ y ∈ Q, ∑ _x ∈ latticeNeighbors y ∩ Q, u y) =
            ∑ y ∈ Q, ∑ x ∈ Q, if y ∈ latticeNeighbors x then u y else 0 := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hcongr :
            (∑ x ∈ Q, if y ∈ latticeNeighbors x then u y else 0) =
              ∑ x ∈ Q, if x ∈ latticeNeighbors y then u y else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hxy : y ∈ latticeNeighbors x
          · have hyx := mem_latticeNeighbors_symm.mp hxy
            simp only [hxy, hyx, ↓reduceIte]
          · have hyx : x ∉ latticeNeighbors y := fun h => hxy (mem_latticeNeighbors_symm.mpr h)
            simp only [hxy, hyx, ↓reduceIte]
        rw [hcongr, ← Finset.sum_filter, Finset.inter_comm]
        rfl
      rw [hlhs, hrhs, Finset.sum_comm]
    rw [hrestrict, hswap]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((latticeNeighbors y ∩ Q).card : ℝ) ≤ 2 * (d : ℝ) := by
      have hn : (latticeNeighbors y ∩ Q).card ≤ 2 * d :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_latticeNeighbors y)
      exact_mod_cast hn
    nlinarith [hu_nn y, hcard]
  have hμ_ge : κ * (Ω.card : ℝ) ≤ ∑ x ∈ Q, (ν x + discreteLaplacian u x) := by
    calc κ * (Ω.card : ℝ)
        = ∑ _x ∈ Ω, κ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ x ∈ Ω, (ν x + discreteLaplacian u x) :=
          (Finset.sum_congr rfl (fun x hx => hμ_act x hx)).symm
      _ ≤ ∑ x ∈ Q, (ν x + discreteLaplacian u x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hΩQ (fun x hx _ => hμ_nn x hx)
  rw [Finset.sum_add_distrib] at hμ_ge
  linarith

/-- Global KKT Laplacian bound for divisible-sandpile partial balayage : if `0 ≤ ν` and KKT `0 ≤ (-Δ_{ℤ^d} u) + κ - ν` holds everywhere on `ℤ^d`,
then `Δ_{ℤ^d} u ≤ κ` everywhere on `ℤ^d`. -/
theorem obstacle_kkt_laplacian_le_kappa {d : ℕ} {κ : ℝ} {u ν : (Fin d → ℤ) → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hkkt : ∀ x, 0 ≤ -discreteLaplacian u x + κ - ν x)
    (x : Fin d → ℤ) :
    discreteLaplacian u x ≤ κ := by
  linarith [hν x, hkkt x]

theorem obstacle_exterior_neighbor_sum_le_kappa {d : ℕ} (Ω : Finset (Fin d → ℤ)) {κ : ℝ}
    {u : (Fin d → ℤ) → ℝ} (hu_ext : ∀ x ∉ Ω, u x = 0)
    (hlap : ∀ x ∉ Ω, discreteLaplacian u x ≤ κ) {x : Fin d → ℤ} (hx : x ∉ Ω) :
    (∑ y ∈ latticeNeighbors x ∩ Ω, u y) ≤ κ := by
  have hx0 : u x = 0 := hu_ext x hx
  have hsum : (∑ y ∈ latticeNeighbors x ∩ Ω, u y) = discreteLaplacian u x := by
    rw [discreteLaplacian_eq_sum_neighbors, hx0, mul_zero, sub_zero,
      ← sum_inter_add_sum_sdiff (latticeNeighbors x) Ω u]
    have hdiff : (∑ y ∈ latticeNeighbors x \ Ω, u y) = 0 :=
      Finset.sum_eq_zero (fun y hy => hu_ext y (Finset.mem_sdiff.mp hy).2)
    linarith
  linarith [hlap x hx]

/-- Parabolic barrier deduced from quadratic domination: for any monotone positive-homogeneous
propagator `P_t` evolving `w ↦ ∑_j (w_j - z_j)²` at `z` as `2 d t`, if
`u(w) ≤ (κ / (2d)) ∑_j (w_j - z_j)²` everywhere, then `P_t u z ≤ κ t`. -/
theorem parabolic_barrier_of_quadratic_domination {d : ℕ} (hd : 1 ≤ d) {κ t : ℝ} (hκ : 0 ≤ κ)
    {u : (Fin d → ℤ) → ℝ} {z : Fin d → ℤ}
    (Pt : ((Fin d → ℤ) → ℝ) → ℝ)
    (hmono : ∀ v₁ v₂ : (Fin d → ℤ) → ℝ, (∀ w, v₁ w ≤ v₂ w) → Pt v₁ ≤ Pt v₂)
    (hsmul : ∀ (c : ℝ) (v : (Fin d → ℤ) → ℝ), 0 ≤ c → Pt (fun w => c * v w) = c * Pt v)
    (hquad : Pt (fun w => ∑ j : Fin d, ((w j - z j : ℝ)) ^ 2) = 2 * (d : ℝ) * t)
    (hu_dom : ∀ w, u w ≤ (κ / (2 * (d : ℝ))) * ∑ j : Fin d, ((w j - z j : ℝ)) ^ 2) :
    Pt u ≤ κ * t := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc Pt u
      ≤ Pt (fun w => (κ / (2 * (d : ℝ))) * ∑ j : Fin d, ((w j - z j : ℝ)) ^ 2) :=
        hmono u _ hu_dom
    _ = (κ / (2 * (d : ℝ))) * Pt (fun w => ∑ j : Fin d, ((w j - z j : ℝ)) ^ 2) :=
        hsmul _ _ (by positivity)
    _ = (κ / (2 * (d : ℝ))) * (2 * (d : ℝ) * t) := by rw [hquad]
    _ = κ * t := by field_simp [hd0.ne']

/-- **Exact Discrete Parabolic Barrier & Ergodic Average Bound:**
If `u ≥ 0` satisfies `u(z) = 0` (`z ∈ Ω^c`) and `Δ_{ℤ^d} u ≤ κ` everywhere on `ℤ^d` (from obstacle
KKT `(-Δ u) + κ - ν ≥ 0` with `ν ≥ 0`), then for any positive Markovian heat propagator `P`
preserving constants and satisfying `∂_s (P_s u z) = P_s (Δ_{ℤ^d} u) z`, one has
`0 ≤ P_t u z ≤ κ t` for all `t > 0`, and the discrete ergodic average satisfies
`(1 / t) ∫_0^t P_s (-Δ_{ℤ^d} u) z ds = -(P_t u z) / t ∈ [-κ, 0]`. -/
theorem discrete_parabolic_barrier_and_ergodic_bound {d : ℕ} {κ t : ℝ} (ht : 0 < t)
    {u : (Fin d → ℤ) → ℝ} {z : Fin d → ℤ}
    (hu_nn : ∀ w, 0 ≤ u w) (huz : u z = 0) (hlap : ∀ w, discreteLaplacian u w ≤ κ)
    (P : ℝ → ((Fin d → ℤ) → ℝ) → ((Fin d → ℤ) → ℝ))
    (hP0 : P 0 u z = u z)
    (hP_zero : P t (fun _ => 0) z = 0)
    (hmono : ∀ s ∈ Set.Icc 0 t, ∀ v₁ v₂ : (Fin d → ℤ) → ℝ,
      (∀ w, v₁ w ≤ v₂ w) → P s v₁ z ≤ P s v₂ z)
    (hconst : ∀ s ∈ Set.Icc 0 t, P s (fun _ => κ) z = κ)
    (hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (fun τ => P τ u z) (P s (discreteLaplacian u) z) s)
    (hneg : ∀ s ∈ Set.Icc 0 t,
      P s (fun w => -discreteLaplacian u w) z = -P s (discreteLaplacian u) z)
    (hint : IntervalIntegrable (fun s => P s (fun w => -discreteLaplacian u w) z) volume 0 t) :
    (0 ≤ P t u z ∧ P t u z ≤ κ * t) ∧
      ((1 / t) * (∫ s in (0 : ℝ)..t, P s (fun w => -discreteLaplacian u w) z) = -(P t u z) / t ∧
        -(P t u z) / t ∈ Set.Icc (-κ) 0) := by
  have hPt_nn : 0 ≤ P t u z := by
    have hm := hmono t ⟨ht.le, le_rfl⟩ (fun _ => 0) u (fun w => hu_nn w)
    rwa [hP_zero] at hm
  let φ : ℝ → ℝ := fun s => κ * s - P s u z
  have hφ_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (κ - P s (discreteLaplacian u) z) s := by
    intro s hs
    have hlin : HasDerivAt (fun τ : ℝ => κ * τ) κ s := by
      simpa using (hasDerivAt_id' s).const_mul κ
    exact hlin.sub (hderiv s hs)
  have hφ_deriv_nn : ∀ s ∈ interior (Set.Icc 0 t), 0 ≤ κ - P s (discreteLaplacian u) z := by
    intro s hs
    have hs_mem : s ∈ Set.Icc 0 t := interior_subset hs
    have hle := hmono s hs_mem (discreteLaplacian u) (fun _ => κ) hlap
    rw [hconst s hs_mem] at hle
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hφ_mono : MonotoneOn φ (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hφ_cont
      (fun s hs => (hφ_deriv s (interior_subset hs)).hasDerivWithinAt) hφ_deriv_nn
  have hφ_le : φ 0 ≤ φ t := hφ_mono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  have hPt_le : P t u z ≤ κ * t := by
    dsimp only [φ] at hφ_le
    rw [mul_zero, zero_sub, hP0, huz, neg_zero] at hφ_le
    linarith
  have hftc :
      (∫ s in (0 : ℝ)..t, P s (fun w => -discreteLaplacian u w) z) = -P t u z := by
    have hcongr :
        (∫ s in (0 : ℝ)..t, P s (fun w => -discreteLaplacian u w) z) =
          ∫ s in (0 : ℝ)..t, -P s (discreteLaplacian u) z := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le ht.le] at hs
      exact hneg s hs
    have hint_neg : IntervalIntegrable (fun s => -P s (discreteLaplacian u) z) volume 0 t :=
      hint.congr (fun s hs => by
        rw [Set.uIoc_of_le ht.le] at hs
        exact hneg s ⟨hs.1.le, hs.2⟩)
    have hd_neg : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun τ => -P τ u z) (-P s (discreteLaplacian u) z) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.le] at hs
      exact (hderiv s hs).neg
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd_neg hint_neg, hP0, huz,
      neg_zero, sub_zero]
  refine ⟨⟨hPt_nn, hPt_le⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hftc]
    ring
  · rw [neg_div, neg_le_neg_iff]
    exact (div_le_iff₀ ht).mpr hPt_le
  · rw [neg_div, Left.neg_nonpos_iff]
    exact div_nonneg hPt_nn ht.le

/-! ### 1.2. Exterior Boundary-Flux Sign & Absorption Layers  -/

/-- Zero extension `z̃ = z 1_Ω` of a function from a finite active set `Ω ⊂ ℤ^d` to `ℤ^d`. -/
def zeroExtend {d : ℕ} (Ω : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if x ∈ Ω then z x else 0

/-- Killed Schrödinger operator `(K v)(x) = 2d v(x) - ∑_{y ∈ Ω : y ~ x} v(y) + (κ / u(x)) v(x)`
on `Ω` . -/
noncomputable def killedOp {d : ℕ} (Ω : Finset (Fin d → ℤ)) (κ : ℝ) (u v : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ℝ :=
  2 * (d : ℝ) * v x - (∑ y ∈ latticeNeighbors x ∩ Ω, v y) + (κ / u x) * v x

/-- Boundary-flux absorption layer `ρ_j(s)`:
`(κ / u(x)) z_j(x)` on `Ω` and `∑_{y ∈ Ω : y ~ x} z_j(y)` on `Ω^c`. -/
noncomputable def boundaryFluxLayer {d : ℕ} (Ω : Finset (Fin d → ℤ)) (κ : ℝ)
    (u z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if x ∈ Ω then (κ / u x) * z x else ∑ y ∈ latticeNeighbors x ∩ Ω, z y

/-- Exact equilibrium identity `(K u)(x) = ν(x)` on `Ω` . -/
theorem killedOp_apply_obstacle {d : ℕ} (Ω : Finset (Fin d → ℤ)) (κ : ℝ)
    (u ν : (Fin d → ℤ) → ℝ) (hu_pos : ∀ x ∈ Ω, u x ≠ 0) (hu_ext : ∀ x ∉ Ω, u x = 0)
    (hpde : ∀ x ∈ Ω, -discreteLaplacian u x + κ = ν x) {x : Fin d → ℤ} (hx : x ∈ Ω) :
    killedOp Ω κ u u x = ν x := by
  unfold killedOp
  have hsum : (∑ y ∈ latticeNeighbors x ∩ Ω, u y) = ∑ y ∈ latticeNeighbors x, u y := by
    rw [← sum_inter_add_sum_sdiff (latticeNeighbors x) Ω u]
    have hdiff : (∑ y ∈ latticeNeighbors x \ Ω, u y) = 0 :=
      Finset.sum_eq_zero (fun y hy => hu_ext y (Finset.mem_sdiff.mp hy).2)
    linarith
  have hdiv : (κ / u x) * u x = κ := div_mul_cancel₀ κ (hu_pos x hx)
  have hlap := discreteLaplacian_eq_sum_neighbors u x
  linarith [hpde x hx, hsum, hdiv, hlap]

/-- **Strict Negativity of Unabsorbed Exterior Boundary Flux:**
Under naive interior-only absorption `ρ_0^{naive} = (κ / u) z_0 1_Ω`, at every exterior boundary
vertex `x ∉ Ω` adjacent to at least one `y_0 ∈ Ω` where `z_0 > 0` (with `z_0 ≥ 0` on `Ω`), the
global PDE residual `(s - Δ_{ℤ^d}) z̃_0(x) - (ν_Ω(x) - ρ_0^{naive}(x))` equals
`-∑_{y ∈ N(x) ∩ Ω} z_0(y) < 0` strictly. -/
theorem naive_extension_boundary_flux_error {d : ℕ} (Ω : Finset (Fin d → ℤ)) (s κ : ℝ)
    (u ν z₀ : (Fin d → ℤ) → ℝ) (hz₀_nn : ∀ y ∈ Ω, 0 ≤ z₀ y)
    {x y₀ : Fin d → ℤ} (hx : x ∉ Ω) (hy₀_nb : y₀ ∈ latticeNeighbors x) (hy₀_Ω : y₀ ∈ Ω)
    (hz₀_pos : 0 < z₀ y₀) :
    (s * zeroExtend Ω z₀ x - discreteLaplacian (zeroExtend Ω z₀) x) -
        (zeroExtend Ω ν x - zeroExtend Ω (fun w => (κ / u w) * z₀ w) x) =
      -(∑ y ∈ latticeNeighbors x ∩ Ω, z₀ y) ∧
      -(∑ y ∈ latticeNeighbors x ∩ Ω, z₀ y) < 0 := by
  have hsum :
      (∑ y ∈ latticeNeighbors x, zeroExtend Ω z₀ y) = ∑ y ∈ latticeNeighbors x ∩ Ω, z₀ y := by
    rw [← sum_inter_add_sum_sdiff (latticeNeighbors x) Ω (zeroExtend Ω z₀)]
    have hinter :
        (∑ y ∈ latticeNeighbors x ∩ Ω, zeroExtend Ω z₀ y) =
          ∑ y ∈ latticeNeighbors x ∩ Ω, z₀ y := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hyΩ := (Finset.mem_inter.mp hy).2
      simp only [zeroExtend, hyΩ, ↓reduceIte]
    have hdiff : (∑ y ∈ latticeNeighbors x \ Ω, zeroExtend Ω z₀ y) = 0 := by
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hyΩ := (Finset.mem_sdiff.mp hy).2
      simp only [zeroExtend, hyΩ, ↓reduceIte]
    linarith
  have heq :
      (s * zeroExtend Ω z₀ x - discreteLaplacian (zeroExtend Ω z₀) x) -
          (zeroExtend Ω ν x - zeroExtend Ω (fun w => (κ / u w) * z₀ w) x) =
        -(∑ y ∈ latticeNeighbors x ∩ Ω, z₀ y) := by
    rw [discreteLaplacian_eq_sum_neighbors, hsum]
    simp only [zeroExtend, hx, ↓reduceIte]
    ring
  have hpos_sum : 0 < ∑ y ∈ latticeNeighbors x ∩ Ω, z₀ y :=
    lt_of_lt_of_le hz₀_pos
      (Finset.single_le_sum (fun y hy => hz₀_nn y (Finset.mem_inter.mp hy).2)
        (Finset.mem_inter.mpr ⟨hy₀_nb, hy₀_Ω⟩))
  exact ⟨heq, neg_lt_zero.mpr hpos_sum⟩

/-- **Exact Global PDE Restoration via Boundary-Flux Absorption:**
Adding the exterior boundary-flux layer `ρ_0 = boundaryFluxLayer Ω κ u z_0` restores the exact
global equation `(s - Δ_{ℤ^d}) z̃_0 = ν_Ω - ρ_0` at **every** `x ∈ ℤ^d` (and similarly
`(s - Δ_{ℤ^d}) z̃_j = s z̃_{j-1} - ρ_j` for higher layers `j ≥ 1`). -/
theorem boundaryFluxLayer_global_pde {d : ℕ} (Ω : Finset (Fin d → ℤ)) (s κ : ℝ)
    (u rhs z : (Fin d → ℤ) → ℝ)
    (hsolve : ∀ y ∈ Ω, s * z y + killedOp Ω κ u z y = rhs y) (x : Fin d → ℤ) :
    s * zeroExtend Ω z x - discreteLaplacian (zeroExtend Ω z) x =
      zeroExtend Ω rhs x - boundaryFluxLayer Ω κ u z x := by
  have hsum :
      (∑ y ∈ latticeNeighbors x, zeroExtend Ω z y) = ∑ y ∈ latticeNeighbors x ∩ Ω, z y := by
    rw [← sum_inter_add_sum_sdiff (latticeNeighbors x) Ω (zeroExtend Ω z)]
    have hinter :
        (∑ y ∈ latticeNeighbors x ∩ Ω, zeroExtend Ω z y) =
          ∑ y ∈ latticeNeighbors x ∩ Ω, z y := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hyΩ := (Finset.mem_inter.mp hy).2
      simp only [zeroExtend, hyΩ, ↓reduceIte]
    have hdiff : (∑ y ∈ latticeNeighbors x \ Ω, zeroExtend Ω z y) = 0 := by
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hyΩ := (Finset.mem_sdiff.mp hy).2
      simp only [zeroExtend, hyΩ, ↓reduceIte]
    linarith
  rw [discreteLaplacian_eq_sum_neighbors, hsum]
  by_cases hx : x ∈ Ω
  · have hs := hsolve x hx
    unfold killedOp at hs
    simp only [zeroExtend, boundaryFluxLayer, hx, ↓reduceIte]
    linarith
  · simp only [zeroExtend, boundaryFluxLayer, hx, ↓reduceIte]
    ring

/-- Scalar Gamma-resolvent Stirling kernel bound (`Spector–Stockdale 2026, Lemma 3.3, p. 14`):
for every integer `j ≥ 0` and every `r ≥ 0`, `r^j e^{-r} / j! ≤ (j + 1)^{-1/2}`. -/
theorem pow_mul_exp_neg_div_factorial_le (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ j * Real.exp (-r) / (j.factorial : ℝ) ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hmax : r ^ j * Real.exp (-r) ≤ (j : ℝ) ^ j * Real.exp (-(j : ℝ)) := by
    cases j with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, neg_zero, Real.exp_zero, one_mul]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    | succ m =>
      set j' : ℝ := ((m + 1 : ℕ) : ℝ)
      have hj'_pos : 0 < j' := by positivity
      have hexp_t : r / j' ≤ Real.exp (r / j' - 1) := by
        have h := Real.add_one_le_exp (r / j' - 1)
        linarith
      have hpow_t : (r / j') ^ (m + 1) ≤ (Real.exp (r / j' - 1)) ^ (m + 1) :=
        pow_le_pow_left₀ (div_nonneg hr hj'_pos.le) hexp_t (m + 1)
      rw [div_pow, ← Real.exp_nat_mul] at hpow_t
      have hmul_exp : (j' : ℝ) * (r / j' - 1) = r - j' := by field_simp [hj'_pos.ne']
      rw [hmul_exp, Real.exp_sub, div_le_div_iff₀ (pow_pos hj'_pos _) (Real.exp_pos j')] at hpow_t
      have h1 : r ^ (m + 1) * Real.exp (-r) * Real.exp j' ≤ j' ^ (m + 1) := by
        calc r ^ (m + 1) * Real.exp (-r) * Real.exp j'
            = r ^ (m + 1) * Real.exp j' * Real.exp (-r) := by ring
          _ ≤ Real.exp r * j' ^ (m + 1) * Real.exp (-r) :=
              mul_le_mul_of_nonneg_right hpow_t (Real.exp_pos _).le
          _ = j' ^ (m + 1) * (Real.exp r * Real.exp (-r)) := by ring
          _ = j' ^ (m + 1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-j')).le
      calc r ^ (m + 1) * Real.exp (-r)
          = r ^ (m + 1) * Real.exp (-r) * (Real.exp j' * Real.exp (-j')) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = r ^ (m + 1) * Real.exp (-r) * Real.exp j' * Real.exp (-j') := by ring
        _ ≤ j' ^ (m + 1) * Real.exp (-j') := h2
  have hsq_ind : ∀ k : ℕ,
      (((k : ℝ) ^ k * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) ^ 2) * ((k : ℝ) + 1) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, pow_one, Nat.factorial_one, div_one]
        have he2 : 2 ≤ Real.exp 1 := by
          have h := Real.add_one_le_exp (1 : ℝ)
          linarith
        have hexp_inv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          simpa using he2
        nlinarith [Real.exp_pos (-1 : ℝ), hexp_inv]
      | succ m =>
        set n : ℕ := m + 1
        have hn_pos : (0 : ℝ) < n := by positivity
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        set y : ℝ := 1 / ((n : ℝ) + 1)
        have hy_pos : 0 < y := by positivity
        have hy_lt1 : y < 1 := by
          simp only [y]
          rw [div_lt_one (by positivity)]
          linarith
        -- Auxiliary calculus bound `-(1 - t) * log(1 - t) ≤ t - t² / 2` on `[0, y]`.
        let φ : ℝ → ℝ := fun t => t - t ^ 2 / 2 + (1 - t) * Real.log (1 - t)
        have hφ_deriv : ∀ t ∈ Set.Icc 0 y, HasDerivAt φ (-t - Real.log (1 - t)) t := by
          intro t ht
          have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hy_lt1]
          have hd1 : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - t) t := by
            have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
              simpa using ((hasDerivAt_pow 2 t).div_const 2)
            exact (hasDerivAt_id' t).sub hsq
          have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
            simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
          have hd_log : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t :=
            hd_sub.log ht1
          have hd2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
              ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t :=
            hd_sub.mul hd_log
          convert hd1.add hd2 using 1
          field_simp [ht1]
          ring
        have hφ_nn : ∀ t ∈ interior (Set.Icc 0 y), 0 ≤ -t - Real.log (1 - t) := by
          intro t ht
          have ht_mem : t ∈ Set.Icc 0 y := interior_subset ht
          have ht_pos : 0 < 1 - t := by linarith [ht_mem.2, hy_lt1]
          have hlog : Real.log (1 - t) ≤ -t := by
            rw [Real.log_le_iff_le_exp ht_pos]
            linarith [Real.add_one_le_exp (-t)]
          linarith
        have hφ_mono : MonotoneOn φ (Set.Icc 0 y) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
            (fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hφ_deriv t (interior_subset ht)).hasDerivWithinAt) hφ_nn
        have hφ_le : φ 0 ≤ φ y := hφ_mono ⟨le_rfl, hy_pos.le⟩ ⟨hy_pos.le, le_rfl⟩ hy_pos.le
        have hφ0 : φ 0 = 0 := by simp [φ]
        have h1my_eq : 1 - y = (n : ℝ) / ((n : ℝ) + 1) := by
          simp only [y]
          field_simp [hn1_ne]
          ring
        have hn_eq : (n : ℝ) = (1 - y) / y := by
          rw [h1my_eq]
          simp only [y]
          field_simp [hn1_ne]
        have hlog_part1 : 2 * (n : ℝ) * Real.log ((((n : ℝ) + 1) / (n : ℝ))) ≤ 2 - y := by
          have hinv : ((n : ℝ) + 1) / (n : ℝ) = (1 - y)⁻¹ := by
            rw [h1my_eq, inv_div]
          rw [hinv, Real.log_inv, hn_eq]
          have hlog_bound : -(1 - y) * Real.log (1 - y) ≤ y - y ^ 2 / 2 := by
            rw [hφ0] at hφ_le
            dsimp only [φ] at hφ_le
            linarith
          have hdiv := div_le_div_of_nonneg_right hlog_bound hy_pos.le
          have hrw1 : 2 * ((1 - y) / y) * (-Real.log (1 - y)) =
              2 * (-(1 - y) * Real.log (1 - y) / y) := by ring
          have hrw2 : 2 * ((y - y ^ 2 / 2) / y) = 2 - y := by
            field_simp [hy_pos.ne']
          linarith
        have hlog_part2 : Real.log (1 + y) ≤ y := by
          rw [Real.log_le_iff_le_exp (by positivity)]
          linarith [Real.add_one_le_exp y]
        have hprod_le_e2 :
            ((((n : ℝ) + 1) / (n : ℝ)) ^ (2 * n)) * (1 + y) ≤ Real.exp 2 := by
          have hpos_lhs : 0 < ((((n : ℝ) + 1) / (n : ℝ)) ^ (2 * n)) * (1 + y) := by positivity
          rw [← Real.log_le_iff_le_exp hpos_lhs, Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
          push_cast
          linarith
        have hstep_ratio :
            (((((n : ℝ) + 1) / (n : ℝ)) ^ n * Real.exp (-1)) ^ 2) *
              (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ 1 := by
          have h1py : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + y := by
            simp only [y]
            field_simp [hn1_ne]
            ring
          rw [h1py, mul_pow, ← pow_mul, mul_comm n 2, ← Real.exp_nat_mul]
          have hexp_m2 : ((2 : ℕ) : ℝ) * (-1 : ℝ) = -2 := by norm_num
          rw [hexp_m2]
          calc ((((n : ℝ) + 1) / (n : ℝ)) ^ (2 * n)) * Real.exp (-2) * (1 + y)
              = ((((n : ℝ) + 1) / (n : ℝ)) ^ (2 * n)) * (1 + y) * Real.exp (-2) := by ring
            _ ≤ Real.exp 2 * Real.exp (-2) :=
                mul_le_mul_of_nonneg_right hprod_le_e2 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hrel :
            (((((n + 1 : ℕ) : ℝ) ^ (n + 1) * Real.exp (-((n + 1 : ℕ) : ℝ)) /
                ((n + 1).factorial : ℝ)) ^ 2) * (((n + 1 : ℕ) : ℝ) + 1)) =
              ((((n : ℝ) ^ n * Real.exp (-(n : ℝ)) / (n.factorial : ℝ)) ^ 2) * ((n : ℝ) + 1)) *
                ((((((n : ℝ) + 1) / (n : ℝ)) ^ n * Real.exp (-1)) ^ 2) *
                  (((n : ℝ) + 2) / ((n : ℝ) + 1))) := by
          rw [Nat.factorial_succ]
          push_cast
          have hexp : Real.exp (-((n : ℝ) + 1)) = Real.exp (-(n : ℝ)) * Real.exp (-1) := by
            rw [← Real.exp_add]; ring_nf
          have hpow1 : ((n : ℝ) + 1) ^ (n + 1) =
              ((n : ℝ) + 1) * ((n : ℝ) ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ n) := by
            rw [pow_succ', ← mul_pow, mul_div_cancel₀ _ hn_pos.ne']
          rw [hexp, hpow1]
          have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfn, hn1_ne]
          ring
        change (((((n + 1 : ℕ) : ℝ) ^ (n + 1) * Real.exp (-((n + 1 : ℕ) : ℝ)) /
            ((n + 1).factorial : ℝ)) ^ 2) * (((n + 1 : ℕ) : ℝ) + 1)) ≤ 1
        rw [hrel]
        calc ((((n : ℝ) ^ n * Real.exp (-(n : ℝ)) / (n.factorial : ℝ)) ^ 2) * ((n : ℝ) + 1)) *
              ((((((n : ℝ) + 1) / (n : ℝ)) ^ n * Real.exp (-1)) ^ 2) *
                (((n : ℝ) + 2) / ((n : ℝ) + 1)))
            ≤ 1 * 1 := mul_le_mul ih hstep_ratio (by positivity) zero_le_one
          _ = 1 := one_mul 1
  have hfac_pos : (0 : ℝ) < j.factorial := by positivity
  have hstep1 :
      r ^ j * Real.exp (-r) / (j.factorial : ℝ) ≤
        (j : ℝ) ^ j * Real.exp (-(j : ℝ)) / (j.factorial : ℝ) :=
    div_le_div_of_nonneg_right hmax hfac_pos.le
  have hrhs_eq : ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((j : ℝ) + 1) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  rw [hrhs_eq]
  refine le_trans hstep1 ?_
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq_le :
      (((j : ℝ) ^ j * Real.exp (-(j : ℝ)) / (j.factorial : ℝ)) * Real.sqrt ((j : ℝ) + 1)) ^ 2 ≤
        1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    exact hsq_ind j
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hsq_le

/-- **Zero-`2d`-Loss `ℓ^∞` Bound on Boundary-Flux Absorption Layers:**
If `u ≥ 0` vanishes outside `Ω`, `u > 0` on `Ω`, `Δ_{ℤ^d} u ≤ κ` on `Ω^c` (`κ ≥ 0`), and `z_j`
satisfies `0 ≤ z_j(y) ≤ (j + 1)^{-1/2} u(y)` on `Ω`, then `0 ≤ ρ_j(s)(x) ≤ (j + 1)^{-1/2} κ`
at **every** `x ∈ ℤ^d` (both inside `Ω` and on `Ω^c`, with zero `2d` trace loss!). -/
theorem boundaryFluxLayer_linfty_le {d : ℕ} (Ω : Finset (Fin d → ℤ)) {κ : ℝ} (hκ : 0 ≤ κ)
    (j : ℕ) (u z_j : (Fin d → ℤ) → ℝ)
    (hu_pos : ∀ y ∈ Ω, 0 < u y) (hu_ext : ∀ x ∉ Ω, u x = 0)
    (hlap_ext : ∀ x ∉ Ω, discreteLaplacian u x ≤ κ)
    (hz_nn : ∀ y ∈ Ω, 0 ≤ z_j y)
    (hz_dom : ∀ y ∈ Ω, z_j y ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * u y)
    (x : Fin d → ℤ) :
    0 ≤ boundaryFluxLayer Ω κ u z_j x ∧
      boundaryFluxLayer Ω κ u z_j x ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * κ := by
  by_cases hx : x ∈ Ω
  · simp only [boundaryFluxLayer, hx, ↓reduceIte]
    have hux := hu_pos x hx
    refine ⟨mul_nonneg (div_nonneg hκ hux.le) (hz_nn x hx), ?_⟩
    calc (κ / u x) * z_j x
        ≤ (κ / u x) * (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * u x) :=
          mul_le_mul_of_nonneg_left (hz_dom x hx) (div_nonneg hκ hux.le)
      _ = ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((κ / u x) * u x) := by ring
      _ = ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * κ := by rw [div_mul_cancel₀ κ hux.ne']
  · simp only [boundaryFluxLayer, hx, ↓reduceIte]
    refine ⟨Finset.sum_nonneg (fun y hy => hz_nn y (Finset.mem_inter.mp hy).2), ?_⟩
    have hnb_le := obstacle_exterior_neighbor_sum_le_kappa Ω hu_ext hlap_ext hx
    calc ∑ y ∈ latticeNeighbors x ∩ Ω, z_j y
        ≤ ∑ y ∈ latticeNeighbors x ∩ Ω, ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * u y :=
          Finset.sum_le_sum (fun y hy => hz_dom y (Finset.mem_inter.mp hy).2)
      _ = ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ∑ y ∈ latticeNeighbors x ∩ Ω, u y := by
          rw [← Finset.mul_sum]
      _ ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * κ :=
          mul_le_mul_of_nonneg_left hnb_le (by positivity)

/-! ### 1.3. Discrete Bessel Heat Kernel & Axis-Jump Riesz Divergence  -/

/-- Modified Bessel function `I_m(x) = ∑_{n=0}^∞ (x / 2)^{m + 2n} / (n! (m + n)!)` of integer
order `m ≥ 0`. -/
noncomputable def besselI (m : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (x / 2) ^ (m + 2 * n) / ((n.factorial : ℝ) * ((m + n).factorial : ℝ))

/-- 1D continuous-time discrete heat kernel `q_t(m) = e^{-2t} I_{|m|}(2t)` on `ℤ`. -/
noncomputable def discreteHeat1D (t : ℝ) (m : ℤ) : ℝ :=
  Real.exp (-2 * t) * besselI m.natAbs (2 * t)

/-- `d`-dimensional discrete heat kernel `p_t^{ℤ^d}(z) = ∏_{j=1}^d q_t(z_j)` on `ℤ^d`. -/
noncomputable def discreteHeatKernel (d : ℕ) (t : ℝ) (z : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, discreteHeat1D t (z j)

theorem summable_besselI_term (m : ℕ) (x : ℝ) :
    Summable (fun n : ℕ =>
      (x / 2) ^ (m + 2 * n) / ((n.factorial : ℝ) * ((m + n).factorial : ℝ))) := by
  have hdom : Summable (fun n : ℕ => |x / 2| ^ m * (((x / 2) ^ 2) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left (|x / 2| ^ m)
  refine Summable.of_norm_bounded hdom (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, pow_add, pow_mul, sq_abs]
  have hf1 : (1 : ℝ) ≤ ((m + n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + n)
  have hf_nn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hfac_abs : |((n.factorial : ℝ) * ((m + n).factorial : ℝ))| =
      (n.factorial : ℝ) * ((m + n).factorial : ℝ) := abs_of_pos (by positivity)
  rw [hfac_abs, mul_div_assoc]
  gcongr
  exact le_mul_of_one_le_right hf_nn.le hf1

theorem besselI_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI m x :=
  tsum_nonneg (fun _ => by positivity)

theorem lead_term_le_besselI (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ m / (m.factorial : ℝ) ≤ besselI m x := by
  unfold besselI
  have h := (summable_besselI_term m x).le_tsum 0 (fun k _ => by positivity)
  simpa using h

theorem one_le_besselI_zero {x : ℝ} (hx : 0 ≤ x) : 1 ≤ besselI 0 x := by
  simpa using lead_term_le_besselI 0 hx

theorem discreteHeat1D_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℤ) : 0 ≤ discreteHeat1D t m :=
  mul_nonneg (Real.exp_pos _).le (besselI_nonneg m.natAbs (by positivity))

theorem discreteHeatKernel_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) :
    0 ≤ discreteHeatKernel d t z :=
  Finset.prod_nonneg (fun j _ => discreteHeat1D_nonneg ht (z j))

private lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs hfgs) hps_nn (le_trans hfa hfga)

/-- Upper bound `discreteHeat1D t m ≤ 1` for all `t ≥ 0` and `m ∈ ℤ`. -/
theorem discreteHeat1D_le_one {t : ℝ} (ht : 0 ≤ t) (m : ℤ) : discreteHeat1D t m ≤ 1 := by
  unfold discreteHeat1D besselI
  have h2t : 2 * t / 2 = t := by ring
  simp_rw [h2t]
  set k := m.natAbs
  have hterm : ∀ n : ℕ,
      t ^ (k + 2 * n) / ((n.factorial : ℝ) * ((k + n).factorial : ℝ)) ≤
        (2 * t) ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ) := by
    intro n
    have hch_eq :
        ((k + 2 * n).choose n : ℝ) * ((n.factorial : ℝ) * ((k + n).factorial : ℝ)) =
          ((k + 2 * n).factorial : ℝ) := by
      have hn_eq : (k + n) + n = k + 2 * n := by omega
      have hnat := Nat.add_choose_mul_factorial_mul_factorial (k + n) n
      rw [hn_eq] at hnat
      have hnat' : (k + 2 * n).choose n * (n.factorial * (k + n).factorial) =
          (k + 2 * n).factorial := by linarith [hnat]
      exact_mod_cast hnat'
    have hch_le : ((k + 2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (k + 2 * n) := by
      exact_mod_cast (k + 2 * n).choose_le_two_pow n
    have hden_pos : (0 : ℝ) < (n.factorial : ℝ) * ((k + n).factorial : ℝ) := by positivity
    have htot_pos : (0 : ℝ) < ((k + 2 * n).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos htot_pos, ← hch_eq]
    calc t ^ (k + 2 * n) * (((k + 2 * n).choose n : ℝ) *
            ((n.factorial : ℝ) * ((k + n).factorial : ℝ)))
        = (((k + 2 * n).choose n : ℝ) * t ^ (k + 2 * n)) *
            ((n.factorial : ℝ) * ((k + n).factorial : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ (k + 2 * n) * t ^ (k + 2 * n)) *
            ((n.factorial : ℝ) * ((k + n).factorial : ℝ)) := by gcongr
      _ = (2 * t) ^ (k + 2 * n) * ((n.factorial : ℝ) * ((k + n).factorial : ℝ)) := by
            rw [← mul_pow]
  have hinj : Function.Injective (fun n : ℕ => k + 2 * n) := by
    intro n₁ n₂ h
    dsimp only at h
    omega
  have hsum_exp : Summable (fun r : ℕ => (2 * t) ^ r / (r.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (2 * t)
  have hsub_le :
      (∑' n : ℕ, t ^ (k + 2 * n) / ((n.factorial : ℝ) * ((k + n).factorial : ℝ))) ≤
        Real.exp (2 * t) := by
    have hs1 : Summable (fun n : ℕ =>
        t ^ (k + 2 * n) / ((n.factorial : ℝ) * ((k + n).factorial : ℝ))) := by
      simpa [h2t] using summable_besselI_term k (2 * t)
    have hs2 : Summable (fun n : ℕ =>
        (2 * t) ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ)) := hsum_exp.comp_injective hinj
    have hcomp_le :
        (∑' n : ℕ, (2 * t) ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ)) ≤
          ∑' r : ℕ, (2 * t) ^ r / (r.factorial : ℝ) := by
      refine hs2.tsum_le_of_sum_le (fun s => ?_)
      rw [← Finset.sum_image (f := fun r : ℕ => (2 * t) ^ r / (r.factorial : ℝ))
        (fun _ _ _ _ h => hinj h)]
      exact hsum_exp.sum_le_tsum (s.image (fun n => k + 2 * n)) (fun _ _ => by positivity)
    have hexp_tsum : (∑' r : ℕ, (2 * t) ^ r / (r.factorial : ℝ)) = Real.exp (2 * t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congr_fun NormedSpace.exp_eq_tsum_div (2 * t)).symm
    exact (hs1.tsum_le_tsum hterm hs2).trans (hcomp_le.trans_eq hexp_tsum)
  calc Real.exp (-2 * t) *
        ∑' n : ℕ, t ^ (k + 2 * n) / ((n.factorial : ℝ) * ((k + n).factorial : ℝ))
      ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
        mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

theorem discreteHeatKernel_le_one (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) :
    discreteHeatKernel d t z ≤ 1 := by
  unfold discreteHeatKernel
  calc (∏ j : Fin d, discreteHeat1D t (z j))
      ≤ ∏ _j : Fin d, (1 : ℝ) :=
        finset_prod_le_prod Finset.univ _ _
          (fun j _ => discreteHeat1D_nonneg ht (z j))
          (fun j _ => discreteHeat1D_le_one ht (z j))
    _ = 1 := Finset.prod_const_one

private lemma factorial_le_pow_self (r : ℕ) : r.factorial ≤ r ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    calc (n + 1) * n.factorial
        ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left (n + 1) ih
      _ ≤ (n + 1) * (n + 1) ^ n :=
          Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := (pow_succ' (n + 1) n).symm

/-- Elementary Gamma upper bound `Γ(d / 2 + 1) ≤ (d / 2)^{d / 2}` for all `d ≥ 2`. -/
theorem gamma_half_add_one_le_rpow {d : ℕ} (hd : 2 ≤ d) :
    Real.Gamma ((d : ℝ) / 2 + 1) ≤ ((d : ℝ) / 2) ^ ((d : ℝ) / 2) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have harg2 : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
      rw [harg2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd3) with rfl | hd4
      · have h52 : ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 := by norm_num
        have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
        rw [h52, Real.Gamma_add_one (by positivity), h32, Real.Gamma_add_one (by positivity),
          Real.Gamma_one_half_eq]
        have hpi_le : Real.sqrt π ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
        have hrhs : (((3 : ℕ) : ℝ) / 2) ^ (((3 : ℕ) : ℝ) / 2) =
            (3 / 2 : ℝ) * Real.sqrt (3 / 2) := by
          push_cast
          have hexp : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
          rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
        rw [hrhs]
        have hsqrt32 : (1 : ℝ) ≤ Real.sqrt (3 / 2) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have ihm := ih m (by omega) hm2
        set a : ℝ := (m : ℝ) / 2 + 1
        have ha_pos : 0 < a := by positivity
        have harg : (((m + 2 : ℕ) : ℝ) / 2 + 1) = a + 1 := by
          simp only [a]; push_cast; ring
        have ha_eq : a = ((m + 2 : ℕ) : ℝ) / 2 := by
          simp only [a]; push_cast; ring
        have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
        rw [harg, Real.Gamma_add_one ha_pos.ne']
        calc a * Real.Gamma ((m : ℝ) / 2 + 1)
            ≤ a * (((m : ℝ) / 2) ^ ((m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left ihm ha_pos.le
          _ ≤ a * (a ^ ((m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hm_pos.le (by simp only [a]; linarith) hm_pos.le) ha_pos.le
          _ = (((m + 2 : ℕ) : ℝ) / 2) ^ (((m + 2 : ℕ) : ℝ) / 2) := by
              rw [← ha_eq]
              have ha_add : a = 1 + (m : ℝ) / 2 := by simp only [a]; ring
              conv_rhs =>
                arg 2
                rw [ha_add]
              rw [Real.rpow_add ha_pos, Real.rpow_one]

/-- Axis-jump radius `r_d = ⌈d^{3/4}⌉₊` along `e_1` . -/
noncomputable def axisJumpRadius (d : ℕ) : ℕ :=
  ⌈(d : ℝ) ^ ((3 : ℝ) / 4)⌉₊

/-- Axis-jump vector `v_d = ⌈d^{3/4}⌉₊ e_1 ∈ ℤ^d` (`d ≥ 1`). -/
noncomputable def axisJumpVec (d : ℕ) (hd : 1 ≤ d) : Fin d → ℤ :=
  Function.update 0 ⟨0, hd⟩ (axisJumpRadius d : ℤ)

/-- Short-time Poisson axis-jump lower bound :
at `t_* = r / (2d)`, `2 p_{r/(2d)}^{ℤ^d}(r e_1) ≥ 2 (2 e d)^{-r}` for every `r ≥ 1` and `d ≥ 1`. -/
theorem two_mul_discreteHeatKernel_axis_ge {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    2 * (2 * Real.exp 1 * (d : ℝ)) ^ (-(r : ℝ)) ≤
      2 * discreteHeatKernel d ((r : ℝ) / (2 * (d : ℝ)))
        (Function.update 0 ⟨0, hd⟩ (r : ℤ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set t := (r : ℝ) / (2 * (d : ℝ))
  have ht_nn : 0 ≤ t := by positivity
  have h2t : 2 * t = (r : ℝ) / (d : ℝ) := by simp only [t]; ring
  let j₀ : Fin d := ⟨0, hd⟩
  let v : Fin d → ℤ := Function.update 0 j₀ (r : ℤ)
  have hv_j0 : discreteHeat1D t (v j₀) ≥
      Real.exp (-(r : ℝ) / (d : ℝ)) * ((2 * (d : ℝ)) ^ (-(r : ℝ))) := by
    have hv0 : (v j₀).natAbs = r := by simp [v]
    unfold discreteHeat1D
    rw [hv0, h2t]
    have hlead := lead_term_le_besselI r (div_nonneg hr0.le hd0.le)
    have harg : ((r : ℝ) / (d : ℝ)) / 2 = (r : ℝ) / (2 * (d : ℝ)) := by ring
    rw [harg] at hlead
    have hfac_pow : ((r.factorial : ℝ)) ≤ (r : ℝ) ^ r := by exact_mod_cast factorial_le_pow_self r
    have hpow_ge :
        (2 * (d : ℝ)) ^ (-(r : ℝ)) ≤
          ((r : ℝ) / (2 * (d : ℝ))) ^ r / (r.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < r.factorial := by positivity
      have h2d_pos : (0 : ℝ) < (2 * (d : ℝ)) ^ r := by positivity
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_eq_one_div, div_pow, div_div,
        div_le_div_iff₀ h2d_pos (mul_pos h2d_pos hfac_pos)]
      nlinarith [h2d_pos, hfac_pow]
    have hexp_eq : Real.exp (-2 * t) = Real.exp (-(r : ℝ) / (d : ℝ)) := by
      congr 1; simp only [t]; ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left (le_trans hpow_ge hlead) (Real.exp_pos _).le
  have hv_other : ∀ j : Fin d, j ≠ j₀ →
      Real.exp (-(r : ℝ) / (d : ℝ)) ≤ discreteHeat1D t (v j) := by
    intro j hj
    have hvj : (v j).natAbs = 0 := by simp [v, hj]
    unfold discreteHeat1D
    rw [hvj, h2t]
    have hexp_eq : Real.exp (-2 * t) = Real.exp (-(r : ℝ) / (d : ℝ)) := by
      congr 1; simp only [t]; ring
    rw [hexp_eq]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_besselI_zero (by positivity))
  have hprod_ge :
      (∏ j : Fin d,
          if j = j₀ then Real.exp (-(r : ℝ) / (d : ℝ)) * (2 * (d : ℝ)) ^ (-(r : ℝ))
          else Real.exp (-(r : ℝ) / (d : ℝ))) ≤
        discreteHeatKernel d t v := by
    unfold discreteHeatKernel
    refine finset_prod_le_prod Finset.univ _ _ (fun j _ => ?_) (fun j _ => ?_)
    · by_cases hj : j = j₀ <;> simp only [hj, ↓reduceIte] <;> positivity
    · by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte]; exact hv_j0
      · simp only [hj, ↓reduceIte]; exact hv_other j hj
  have hprod_eval :
      (∏ j : Fin d,
          if j = j₀ then Real.exp (-(r : ℝ) / (d : ℝ)) * (2 * (d : ℝ)) ^ (-(r : ℝ))
          else Real.exp (-(r : ℝ) / (d : ℝ))) =
        (2 * Real.exp 1 * (d : ℝ)) ^ (-(r : ℝ)) := by
    have hsplit : ∀ j : Fin d,
        (if j = j₀ then Real.exp (-(r : ℝ) / (d : ℝ)) * (2 * (d : ℝ)) ^ (-(r : ℝ))
        else Real.exp (-(r : ℝ) / (d : ℝ))) =
          Real.exp (-(r : ℝ) / (d : ℝ)) *
            if j = j₀ then (2 * (d : ℝ)) ^ (-(r : ℝ)) else 1 := by
      intro j
      by_cases hj : j = j₀ <;> simp [hj]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    have hmul_d : (d : ℝ) * (-(r : ℝ) / (d : ℝ)) = -(r : ℝ) := by field_simp [hd0.ne']
    have hite_prod :
        (∏ j : Fin d, if j = j₀ then (2 * (d : ℝ)) ^ (-(r : ℝ)) else (1 : ℝ)) =
          (2 * (d : ℝ)) ^ (-(r : ℝ)) := by simp
    rw [hmul_d, hite_prod]
    have hexp_rpow : Real.exp (-(r : ℝ)) = (Real.exp 1) ^ (-(r : ℝ)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    rw [hexp_rpow, ← Real.mul_rpow (Real.exp_pos 1).le (by positivity)]
    congr 1
    ring
  rw [← hprod_eval]
  exact mul_le_mul_of_nonneg_left hprod_ge (by norm_num)

/-- **Axis-Jump Riesz-Variation Divergence:**
For every constant `C > 0`, the ratio of the short-time axis-jump heat amplitude
`2 p_{r_d/(2d)}^{ℤ^d}(r_d e_1)` (`r_d = ⌈d^{3/4}⌉₊`) — and hence any total-variation integral
`P_{ℤ^d}(r_d e_1) ≥ 2 p_{r_d/(2d)}^{ℤ^d}(r_d e_1)` — to the Euclidean Riesz majorant
`C^d Γ(d / 2 + 1) ⌈d^{3/4}⌉₊^{-(d + 2)}` diverges super-exponentially to `+∞` as `d → ∞`. -/
theorem axis_jump_riesz_divergence {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto
      (fun d : ℕ =>
        if hd : 1 ≤ d then
          (2 * discreteHeatKernel d ((axisJumpRadius d : ℝ) / (2 * (d : ℝ)))
              (axisJumpVec d hd)) /
            (C ^ d * Real.Gamma ((d : ℝ) / 2 + 1) *
              (axisJumpRadius d : ℝ) ^ (-((d : ℝ) + 2)))
        else 0)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set K : ℝ := C * (2 * Real.exp 1) ^ ((1 : ℝ) / 6)
  have hK_pos : 0 < K := by positivity
  set d₀ : ℕ := max 4096 (max ⌈(2 * K) ^ (12 : ℕ)⌉₊ ⌈max B 1⌉₊)
  refine ⟨d₀, fun d hd_ge => ?_⟩
  have hd_4096 : 4096 ≤ d := le_trans (le_max_left _ _) hd_ge
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  simp only [hd1, ↓reduceDIte]
  set r := axisJumpRadius d
  have hr_ge_d34 : (d : ℝ) ^ ((3 : ℝ) / 4) ≤ (r : ℝ) := Nat.le_ceil _
  have hd34_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
  have hr1 : 1 ≤ r := by
    have hr_real : (1 : ℝ) ≤ r := le_trans hd34_ge1 hr_ge_d34
    exact_mod_cast hr_real
  -- Step 1: `r = ⌈d^{3/4}⌉₊ ≤ d / 6` for `d ≥ 4096 = 8^4`.
  have hd14_ge8 : (8 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4096 : ((8 : ℝ) ^ (4 : ℕ)) ≤ (d : ℝ) := by
      have hd_r : (4096 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_4096
      linarith
    calc (8 : ℝ)
        = (((8 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4096 (by norm_num)
  have hd34_le : (d : ℝ) ^ ((3 : ℝ) / 4) ≤ (d : ℝ) / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hd14_ge8 (by positivity : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 4))
    rw [← Real.rpow_add hd0] at hmul
    have hexp1 : (1 : ℝ) / 4 + (3 : ℝ) / 4 = 1 := by norm_num
    rw [hexp1, Real.rpow_one] at hmul
    linarith
  have hr_le_d6 : (r : ℝ) ≤ (d : ℝ) / 6 := by
    have hlt : (r : ℝ) < (d : ℝ) ^ ((3 : ℝ) / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hd_ge_4096 : (4096 : ℝ) ≤ d := by exact_mod_cast hd_4096
    linarith
  -- Step 2: Lower bound numerator by `2 * (2 e d)^{-d / 6}`.
  have hnum_ge :
      2 * (2 * Real.exp 1 * (d : ℝ)) ^ (-(d : ℝ) / 6) ≤
        2 * discreteHeatKernel d ((r : ℝ) / (2 * (d : ℝ))) (axisJumpVec d hd1) := by
    have hbase_ge1 : 1 ≤ 2 * Real.exp 1 * (d : ℝ) := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
    have hrpow_mono :
        (2 * Real.exp 1 * (d : ℝ)) ^ (-(d : ℝ) / 6) ≤
          (2 * Real.exp 1 * (d : ℝ)) ^ (-(r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left hrpow_mono (by norm_num))
      (two_mul_discreteHeatKernel_axis_ge hd1 hr1)
  -- Step 3: Upper bound denominator by `C^d * d^{-d / 4}`.
  have hden_pos :
      0 < C ^ d * Real.Gamma ((d : ℝ) / 2 + 1) * (r : ℝ) ^ (-((d : ℝ) + 2)) := by
    have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    positivity
  have hden_le :
      C ^ d * Real.Gamma ((d : ℝ) / 2 + 1) * (r : ℝ) ^ (-((d : ℝ) + 2)) ≤
        C ^ d * (d : ℝ) ^ (-(d : ℝ) / 4) := by
    have hG_le : Real.Gamma ((d : ℝ) / 2 + 1) ≤ (d : ℝ) ^ ((d : ℝ) / 2) := by
      calc Real.Gamma ((d : ℝ) / 2 + 1)
          ≤ ((d : ℝ) / 2) ^ ((d : ℝ) / 2) := gamma_half_add_one_le_rpow hd2
        _ ≤ (d : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hr_rpow_le : (r : ℝ) ^ (-((d : ℝ) + 2)) ≤ (d : ℝ) ^ (-(3 : ℝ) / 4 * (d : ℝ)) := by
      have hr_ge1 : (1 : ℝ) ≤ r := le_trans hd34_ge1 hr_ge_d34
      have h1 : (r : ℝ) ^ (-((d : ℝ) + 2)) ≤ (r : ℝ) ^ (-(d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith)
      have h2 : (r : ℝ) ^ (-(d : ℝ)) ≤ ((d : ℝ) ^ ((3 : ℝ) / 4)) ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hr_ge_d34 (by positivity))
      rw [← Real.rpow_mul hd0.le] at h2
      have hexp : ((3 : ℝ) / 4) * (-(d : ℝ)) = -(3 : ℝ) / 4 * (d : ℝ) := by ring
      rw [hexp] at h2
      exact le_trans h1 h2
    calc C ^ d * Real.Gamma ((d : ℝ) / 2 + 1) * (r : ℝ) ^ (-((d : ℝ) + 2))
        ≤ C ^ d * (d : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-(3 : ℝ) / 4 * (d : ℝ)) := by
          have hr_nn : 0 ≤ (r : ℝ) ^ (-((d : ℝ) + 2)) := by
            have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
            positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hG_le (by positivity)) hr_rpow_le
            hr_nn (by positivity)
      _ = C ^ d * ((d : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-(3 : ℝ) / 4 * (d : ℝ))) := by ring
      _ = C ^ d * (d : ℝ) ^ (-(d : ℝ) / 4) := by
          rw [← Real.rpow_add hd0]
          congr 2
          ring
  -- Step 4: Combine to obtain `≥ 2 * ((d^{1/12} / K)^d) ≥ 2 * 2^d ≥ B`.
  have hquot_ge :
      2 * (((d : ℝ) ^ ((1 : ℝ) / 12) / K) ^ d) ≤
        (2 * discreteHeatKernel d ((r : ℝ) / (2 * (d : ℝ))) (axisJumpVec d hd1)) /
          (C ^ d * Real.Gamma ((d : ℝ) / 2 + 1) * (r : ℝ) ^ (-((d : ℝ) + 2))) := by
    have halg :
        (2 * (2 * Real.exp 1 * (d : ℝ)) ^ (-(d : ℝ) / 6)) /
            (C ^ d * (d : ℝ) ^ (-(d : ℝ) / 4)) =
          2 * (((d : ℝ) ^ ((1 : ℝ) / 12) / K) ^ d) := by
      rw [Real.mul_rpow (by positivity) hd0.le]
      have h1 : (2 * Real.exp 1) ^ (-(d : ℝ) / 6) =
          (((2 * Real.exp 1) ^ ((1 : ℝ) / 6)) ^ d)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
        congr 1; ring
      have h2 : (d : ℝ) ^ (-(d : ℝ) / 6) / (d : ℝ) ^ (-(d : ℝ) / 4) =
          ((d : ℝ) ^ ((1 : ℝ) / 12)) ^ d := by
        rw [← Real.rpow_sub hd0, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        congr 1; ring
      rw [h1, div_pow]
      simp only [K]
      rw [mul_pow]
      have hC_ne : C ^ d ≠ 0 := pow_ne_zero d hC.ne'
      have he_ne : ((2 * Real.exp 1) ^ ((1 : ℝ) / 6)) ^ d ≠ 0 := by positivity
      have hd4_ne : (d : ℝ) ^ (-(d : ℝ) / 4) ≠ 0 := by positivity
      calc 2 * ((((2 * Real.exp 1) ^ ((1 : ℝ) / 6)) ^ d)⁻¹ * (d : ℝ) ^ (-(d : ℝ) / 6)) /
              (C ^ d * (d : ℝ) ^ (-(d : ℝ) / 4))
          = 2 * ((d : ℝ) ^ (-(d : ℝ) / 6) / (d : ℝ) ^ (-(d : ℝ) / 4)) /
              (C ^ d * (((2 * Real.exp 1) ^ ((1 : ℝ) / 6)) ^ d)) := by
            field_simp [hC_ne, he_ne, hd4_ne]
        _ = 2 * (((d : ℝ) ^ ((1 : ℝ) / 12)) ^ d /
              (C ^ d * ((2 * Real.exp 1) ^ ((1 : ℝ) / 6)) ^ d)) := by
            rw [h2, mul_div_assoc]
    rw [← halg]
    exact le_trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
      (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
  have hd_K : ⌈(2 * K) ^ (12 : ℕ)⌉₊ ≤ d :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd_ge)
  have hbase_ge2 : 2 ≤ (d : ℝ) ^ ((1 : ℝ) / 12) / K := by
    rw [le_div_iff₀ hK_pos]
    have hd_ge_pow : (2 * K) ^ (12 : ℕ) ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hd_K)
    calc 2 * K
        = (((2 * K) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_le_rpow (by positivity) hd_ge_pow (by norm_num)
  have hd_B : ⌈max B 1⌉₊ ≤ d :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_ge)
  have hB_le_d : B ≤ (d : ℝ) :=
    le_trans (le_max_left B 1) (le_trans (Nat.le_ceil _) (by exact_mod_cast hd_B))
  have hd_lt_2d : (d : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
    have hnat : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    have hreal : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hnat
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
  have h2d_le : 2 * (2 : ℝ) ^ d ≤ 2 * (((d : ℝ) ^ ((1 : ℝ) / 12) / K) ^ d) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase_ge2 d) (by norm_num)
  linarith

/-! ## 2. Discrete Euclidean Balls, Unit-Cube Volume Sandwich, & `2^m` Strong `(ℓ¹, ℓ¹)` Bound -/

/-- Discrete Euclidean ball `B_k^d = {z ∈ ℤ^d : ∑_{j=1}^d |z_j|² ≤ k}`. -/
def discreteEuclidBall (d k : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
    (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 ≤ k)

@[simp]
theorem mem_discreteEuclidBall_iff {d k : ℕ} {z : Fin d → ℤ} :
    z ∈ discreteEuclidBall d k ↔ (∑ j : Fin d, (z j).natAbs ^ 2) ≤ k := by
  simp only [discreteEuclidBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨fun j => ?_, h⟩⟩
  have hj_sq : (z j).natAbs ^ 2 ≤ k :=
    le_trans (Finset.single_le_sum (f := fun i : Fin d => (z i).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) h
  have hj_le : (z j).natAbs ≤ (z j).natAbs ^ 2 := by
    set m := (z j).natAbs
    cases m <;> nlinarith
  have hjk : (z j).natAbs ≤ k := le_trans hj_le hj_sq
  omega

theorem mem_discreteEuclidBall_iff_real_sq {d k : ℕ} {z : Fin d → ℤ} :
    z ∈ discreteEuclidBall d k ↔ (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ (k : ℝ) := by
  rw [mem_discreteEuclidBall_iff]
  have hsum_eq :
      ((∑ j : Fin d, (z j).natAbs ^ 2 : ℕ) : ℝ) = ∑ j : Fin d, ((z j : ℝ)) ^ 2 := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp
  constructor
  · intro h
    rw [← hsum_eq]
    exact_mod_cast h
  · intro h
    rw [← hsum_eq] at h
    exact_mod_cast h

theorem zero_mem_discreteEuclidBall (d k : ℕ) : (0 : Fin d → ℤ) ∈ discreteEuclidBall d k := by
  simp

theorem card_discreteEuclidBall_pos (d k : ℕ) : 0 < (discreteEuclidBall d k).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_discreteEuclidBall d k⟩

theorem discreteEuclidBall_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    discreteEuclidBall d k₁ ⊆ discreteEuclidBall d k₂ := by
  intro z hz
  rw [mem_discreteEuclidBall_iff] at hz ⊢
  exact le_trans hz h

theorem card_discreteEuclidBall_mono (d : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (discreteEuclidBall d k₁).card ≤ (discreteEuclidBall d k₂).card :=
  Finset.card_le_card (discreteEuclidBall_mono h)

@[simp]
theorem card_discreteEuclidBall_zero (d : ℕ) : (discreteEuclidBall d 0).card = 1 := by
  have heq : discreteEuclidBall d 0 = {0} := by
    ext z
    simp only [mem_discreteEuclidBall_iff, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
      forall_true_left, Finset.mem_singleton]
    constructor
    · intro hz
      ext j
      have hj := hz j
      have h0 : (z j).natAbs = 0 := by nlinarith
      exact Int.natAbs_eq_zero.mp h0
    · rintro rfl j
      simp
  rw [heq, Finset.card_singleton]

theorem discreteEuclidBall_one_eq (d : ℕ) :
    discreteEuclidBall d 1 = insert 0 (latticeNeighbors 0) := by
  ext z
  simp only [mem_discreteEuclidBall_iff, Finset.mem_insert, mem_latticeNeighbors_iff]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, z j₀ ≠ 0 := Function.ne_iff.mp hz0
      have hj₀_pos : 1 ≤ (z j₀).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hj₀)
      have hj₀_sq_ge : 1 ≤ (z j₀).natAbs ^ 2 := by nlinarith
      have herase := Finset.add_sum_erase Finset.univ (fun j : Fin d => (z j).natAbs ^ 2)
        (Finset.mem_univ j₀)
      have hj₀_sq_eq : (z j₀).natAbs ^ 2 = 1 := by omega
      have hrest_zero : (∑ j ∈ Finset.univ.erase j₀, (z j).natAbs ^ 2) = 0 := by omega
      have hj₀_abs : (z j₀).natAbs = 1 := by nlinarith
      have hrest : ∀ j : Fin d, j ≠ j₀ → z j = 0 := by
        intro j hj
        have hsq0 : (z j).natAbs ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff.mp hrest_zero) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have ha0 : (z j).natAbs = 0 := by nlinarith
        exact Int.natAbs_eq_zero.mp ha0
      refine ⟨j₀, ?_⟩
      have hpm : z j₀ = 1 ∨ z j₀ = -1 := by omega
      rcases hpm with h1 | hm1
      · left
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [h1]
        · simp [hj, hrest j hj]
      · right
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [hm1]
        · simp [hj, hrest j hj]
  · rintro (rfl | ⟨j₀, rfl | rfl⟩)
    · simp
    · have hite : ∀ j : Fin d,
          ((Function.update (0 : Fin d → ℤ) j₀ ((0 : Fin d → ℤ) j₀ + 1) j).natAbs ^ 2) =
            if j = j₀ then 1 else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [hj]
      simp_rw [hite]
      simp
    · have hite : ∀ j : Fin d,
          ((Function.update (0 : Fin d → ℤ) j₀ ((0 : Fin d → ℤ) j₀ - 1) j).natAbs ^ 2) =
            if j = j₀ then 1 else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [hj]
      simp_rw [hite]
      simp

@[simp]
theorem card_discreteEuclidBall_one (d : ℕ) : (discreteEuclidBall d 1).card = 2 * d + 1 := by
  rw [discreteEuclidBall_one_eq, Finset.card_insert_of_notMem (self_notMem_latticeNeighbors 0),
    card_latticeNeighbors]

/-! ### 2.1. Unit-Cube Euclidean Volume Sandwich -/

/-- Embedding `ℤ^d → EuclideanSpace ℝ (Fin d)` of integer lattice points. -/
noncomputable def latticeToEuclid {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (z j : ℝ))

/-- Half-open unit cube `z + [-1/2, 1/2)^d` in `Fin d → ℝ`. -/
noncomputable def piUnitCube (d : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun j : Fin d => Set.Ico ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2))

/-- Open unit cube `z + (-1/2, 1/2)^d` in `Fin d → ℝ`. -/
noncomputable def piOpenUnitCube (d : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun j : Fin d => Set.Ioo ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2))

/-- Half-open unit cube `Q_z = z + [-1/2, 1/2)^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidUnitCube (d : ℕ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' piUnitCube d z

/-- Open unit cube `Q_z^∘ = z + (-1/2, 1/2)^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidOpenUnitCube (d : ℕ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' piOpenUnitCube d z

theorem measurableSet_euclidUnitCube (d : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (euclidUnitCube d z) :=
  (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.measurable
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico))

theorem measurableSet_euclidOpenUnitCube (d : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (euclidOpenUnitCube d z) :=
  (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.measurable
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))

theorem euclidOpenUnitCube_subset_euclidUnitCube (d : ℕ) (z : Fin d → ℤ) :
    euclidOpenUnitCube d z ⊆ euclidUnitCube d z := by
  intro x hx
  simp only [euclidOpenUnitCube, piOpenUnitCube, euclidUnitCube, piUnitCube, Set.mem_preimage,
    Set.mem_pi, Set.mem_univ, forall_true_left] at hx ⊢
  exact fun j => Set.Ioo_subset_Ico_self (hx j)

theorem mem_euclidUnitCube_iff_floor {d : ℕ} {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidUnitCube d z ↔ ∀ j : Fin d, ⌊x.ofLp j + 1 / 2⌋ = z j := by
  simp only [euclidUnitCube, piUnitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Ico, Int.floor_eq_iff]
  refine forall_congr' (fun j => ?_)
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem pairwise_disjoint_euclidUnitCube (d : ℕ) :
    Pairwise (fun z₁ z₂ : Fin d → ℤ => Disjoint (euclidUnitCube d z₁) (euclidUnitCube d z₂)) := by
  intro z₁ z₂ hz
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_euclidUnitCube_iff_floor] at hx₁ hx₂
  exact hz (funext (fun j => (hx₁ j).symm.trans (hx₂ j)))

theorem pairwise_disjoint_euclidOpenUnitCube (d : ℕ) :
    Pairwise (fun z₁ z₂ : Fin d → ℤ =>
      Disjoint (euclidOpenUnitCube d z₁) (euclidOpenUnitCube d z₂)) :=
  fun z₁ z₂ hz => (pairwise_disjoint_euclidUnitCube d hz).mono
    (euclidOpenUnitCube_subset_euclidUnitCube d z₁)
    (euclidOpenUnitCube_subset_euclidUnitCube d z₂)

theorem volume_euclidUnitCube (d : ℕ) (z : Fin d → ℤ) : volume (euclidUnitCube d z) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_euclidUnitCube d z).nullMeasurableSet]
  change Measure.pi (fun _ : Fin d => volume) (piUnitCube d z) = 1
  unfold piUnitCube
  rw [Measure.pi_pi]
  have h1 : ∀ j : Fin d, volume (Set.Ico ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2)) = 1 := by
    intro j
    rw [Real.volume_Ico]
    ring_nf
    exact ENNReal.ofReal_one
  simp_rw [h1]
  simp

theorem volume_euclidOpenUnitCube (d : ℕ) (z : Fin d → ℤ) :
    volume (euclidOpenUnitCube d z) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_euclidOpenUnitCube d z).nullMeasurableSet]
  change Measure.pi (fun _ : Fin d => volume) (piOpenUnitCube d z) = 1
  unfold piOpenUnitCube
  rw [Measure.pi_pi]
  have h1 : ∀ j : Fin d, volume (Set.Ioo ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2)) = 1 := by
    intro j
    rw [Real.volume_Ioo]
    ring_nf
    exact ENNReal.ofReal_one
  simp_rw [h1]
  simp

theorem norm_sub_latticeToEuclid_le {d : ℕ} {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclidUnitCube d z) :
    ‖x - latticeToEuclid z‖ ≤ Real.sqrt (d : ℝ) / 2 := by
  have hsq : ‖x - latticeToEuclid z‖ ^ 2 ≤ (d : ℝ) / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [euclidUnitCube, piUnitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ico] at hx
    calc ∑ j : Fin d, ‖(x - latticeToEuclid z) j‖ ^ 2
        ≤ ∑ _j : Fin d, ((1 : ℝ) / 4) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hj : |x.ofLp j - (z j : ℝ)| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
          have hnorm_j : ‖(x - latticeToEuclid z) j‖ = |x.ofLp j - (z j : ℝ)| := rfl
          rw [hnorm_j]
          nlinarith [abs_nonneg (x.ofLp j - (z j : ℝ)), hj]
      _ = (d : ℝ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdiv : Real.sqrt ((d : ℝ) / 4) = Real.sqrt (d : ℝ) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← hdiv, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

theorem norm_sub_latticeToEuclid_lt {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclidOpenUnitCube d z) :
    ‖x - latticeToEuclid z‖ < Real.sqrt (d : ℝ) / 2 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hsq : ‖x - latticeToEuclid z‖ ^ 2 < (d : ℝ) / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [euclidOpenUnitCube, piOpenUnitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ioo] at hx
    calc ∑ j : Fin d, ‖(x - latticeToEuclid z) j‖ ^ 2
        < ∑ _j : Fin d, ((1 : ℝ) / 4) := by
          refine Finset.sum_lt_sum_of_nonempty hne (fun j _ => ?_)
          have hj : |x.ofLp j - (z j : ℝ)| < 1 / 2 :=
            abs_lt.mpr ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
          have hnorm_j : ‖(x - latticeToEuclid z) j‖ = |x.ofLp j - (z j : ℝ)| := rfl
          rw [hnorm_j]
          nlinarith [abs_nonneg (x.ofLp j - (z j : ℝ)), hj]
      _ = (d : ℝ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdiv : Real.sqrt ((d : ℝ) / 4) = Real.sqrt (d : ℝ) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← hdiv, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- Outer unit-cube inclusion :
for every `z ∈ B_k^d`, `Q_z ⊆ closedBall(0, √k + √d / 2)` and (when `d ≥ 1`)
`Q_z^∘ ⊆ ball(0, √k + √d / 2)`. -/
theorem euclidUnitCube_subset_closedBall {d k : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ discreteEuclidBall d k) :
    euclidUnitCube d z ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz_norm : ‖latticeToEuclid z‖ ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hnorm_sq : (∑ j : Fin d, ‖(latticeToEuclid z) j‖ ^ 2) = ∑ j : Fin d, ((z j : ℝ)) ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by change |(z j : ℝ)| ^ 2 = _; exact sq_abs _)
    rw [hnorm_sq]
    exact mem_discreteEuclidBall_iff_real_sq.mp hz
  calc ‖x‖ = ‖latticeToEuclid z + (x - latticeToEuclid z)‖ := by abel_nf
    _ ≤ ‖latticeToEuclid z‖ + ‖x - latticeToEuclid z‖ := norm_add_le _ _
    _ ≤ Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2 :=
        add_le_add hz_norm (norm_sub_latticeToEuclid_le hx)

theorem euclidOpenUnitCube_subset_ball {d k : ℕ} (hd : 1 ≤ d) {z : Fin d → ℤ}
    (hz : z ∈ discreteEuclidBall d k) :
    euclidOpenUnitCube d z ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hz_norm : ‖latticeToEuclid z‖ ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hnorm_sq : (∑ j : Fin d, ‖(latticeToEuclid z) j‖ ^ 2) = ∑ j : Fin d, ((z j : ℝ)) ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by change |(z j : ℝ)| ^ 2 = _; exact sq_abs _)
    rw [hnorm_sq]
    exact mem_discreteEuclidBall_iff_real_sq.mp hz
  calc ‖x‖ = ‖latticeToEuclid z + (x - latticeToEuclid z)‖ := by abel_nf
    _ ≤ ‖latticeToEuclid z‖ + ‖x - latticeToEuclid z‖ := norm_add_le _ _
    _ < Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2 :=
        add_lt_add_of_le_of_lt hz_norm (norm_sub_latticeToEuclid_lt hd hx)

/-- **Outer Euclidean Unit-Cube Packing Bound:**
For all `d ≥ 1` and `k : ℕ`, `|B_k^d| ≤ ω_d (√k + √d / 2)^d`. -/
theorem card_discreteEuclidBall_le_omega_n {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ((discreteEuclidBall d k).card : ℝ) ≤
      omega_n d * (Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2) ^ d := by
  set R := Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR_pos : 0 < R := by
    have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
    positivity
  have hsub :
      (⋃ z ∈ discreteEuclidBall d k, euclidOpenUnitCube d z) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Set.iUnion₂_subset (fun z hz => euclidOpenUnitCube_subset_ball hd hz)
  have hdisj : Set.PairwiseDisjoint (discreteEuclidBall d k : Set (Fin d → ℤ))
      (euclidOpenUnitCube d) :=
    (pairwise_disjoint_euclidOpenUnitCube d).set_pairwise _
  have hvol_union :
      volume (⋃ z ∈ discreteEuclidBall d k, euclidOpenUnitCube d z) =
        ((discreteEuclidBall d k).card : ENNReal) := by
    rw [measure_biUnion_finset hdisj (fun z _ => measurableSet_euclidOpenUnitCube d z)]
    simp_rw [volume_euclidOpenUnitCube]
    simp
  have hvol_le :
      ((discreteEuclidBall d k).card : ENNReal) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [← hvol_union]
    exact measure_mono hsub
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hreal_le := ENNReal.toReal_mono hfin hvol_le
  rw [ENNReal.toReal_natCast] at hreal_le
  exact hreal_le.trans_eq (volume_real_ball_eq_omega_n hd 0 hR_pos)

/-- Inner Euclidean unit-cube covering: whenever `√d / 2 < √k`, the unit cubes `Q_z` (`z ∈ B_k^d`) cover
`ball(0, √k - √d / 2)`. -/
theorem ball_subset_biUnion_euclidUnitCube (d k : ℕ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2) ⊆
      ⋃ z ∈ discreteEuclidBall d k, euclidUnitCube d z := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let z : Fin d → ℤ := fun j => ⌊x.ofLp j + 1 / 2⌋
  have hxz : x ∈ euclidUnitCube d z := mem_euclidUnitCube_iff_floor.mpr (fun _ => rfl)
  have hz_ball : z ∈ discreteEuclidBall d k := by
    rw [mem_discreteEuclidBall_iff_real_sq]
    have hdist := norm_sub_latticeToEuclid_le hxz
    have hnorm_lt : ‖latticeToEuclid z‖ < Real.sqrt (k : ℝ) := by
      calc ‖latticeToEuclid z‖
          = ‖x - (x - latticeToEuclid z)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - latticeToEuclid z‖ := norm_sub_le _ _
        _ < (Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2) + Real.sqrt (d : ℝ) / 2 :=
            add_lt_add_of_lt_of_le hx hdist
        _ = Real.sqrt (k : ℝ) := sub_add_cancel _ _
    have hsq_lt : ‖latticeToEuclid z‖ ^ 2 < (Real.sqrt (k : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (Nat.cast_nonneg k), PiLp.norm_sq_eq_of_L2] at hsq_lt
    have hnorm_sq : (∑ j : Fin d, ‖(latticeToEuclid z) j‖ ^ 2) = ∑ j : Fin d, ((z j : ℝ)) ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by change |(z j : ℝ)| ^ 2 = _; exact sq_abs _)
    rw [hnorm_sq] at hsq_lt
    exact hsq_lt.le
  exact Set.mem_iUnion₂.mpr ⟨z, hz_ball, hxz⟩

/-- **Inner Euclidean Unit-Cube Covering Bound:**
For `d ≥ 1` and `√d / 2 < √k`, `ω_d (√k - √d / 2)^d ≤ |B_k^d|`. -/
theorem omega_n_mul_sub_pow_le_card_discreteEuclidBall {d k : ℕ} (hd : 1 ≤ d)
    (hR : Real.sqrt (d : ℝ) / 2 < Real.sqrt (k : ℝ)) :
    omega_n d * (Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2) ^ d ≤
      ((discreteEuclidBall d k).card : ℝ) := by
  set R := Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2
  have hR_pos : 0 < R := sub_pos.mpr hR
  have hdisj : Set.PairwiseDisjoint (discreteEuclidBall d k : Set (Fin d → ℤ))
      (euclidUnitCube d) :=
    (pairwise_disjoint_euclidUnitCube d).set_pairwise _
  have hvol_le :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤
        ((discreteEuclidBall d k).card : ENNReal) := by
    calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
        ≤ volume (⋃ z ∈ discreteEuclidBall d k, euclidUnitCube d z) :=
          measure_mono (ball_subset_biUnion_euclidUnitCube d k)
      _ = ∑ _z ∈ discreteEuclidBall d k, (1 : ENNReal) := by
          rw [measure_biUnion_finset hdisj (fun z _ => measurableSet_euclidUnitCube d z)]
          simp_rw [volume_euclidUnitCube]
      _ = ((discreteEuclidBall d k).card : ENNReal) := by simp
  have hfin : ((discreteEuclidBall d k).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hreal_le := ENNReal.toReal_mono hfin hvol_le
  rw [ENNReal.toReal_natCast] at hreal_le
  exact (volume_real_ball_eq_omega_n hd 0 hR_pos).symm.trans_le hreal_le

/-! ### 2.2. Two-Sided Stirling Sandwich for `ω_d` and Macroscopic Volume Bounds on `k ≥ d³` -/

private lemma exp_half_lt_two_aux : Real.exp ((1 : ℝ) / 2) < 2 := by
  have hneg := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
  rw [Real.exp_neg] at hneg
  have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right hneg hpos
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

private lemma exp_one_lt_four_aux : Real.exp 1 < 4 := by
  have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 < 2 ^ 2 :=
    pow_lt_pow_left₀ exp_half_lt_two_aux (Real.exp_pos _).le (by norm_num)
  rw [← Real.exp_nat_mul] at hsq
  have hmul : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
  rw [hmul] at hsq
  norm_num at hsq
  exact hsq

/-- Lower Gamma bound `((d / (2e))^{d / 2}) ≤ Γ(d / 2 + 1)` across all `d ≥ 1`. -/
theorem gamma_half_add_one_ge_stirling {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have harg : ((1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 := by norm_num
      rw [harg, Real.Gamma_add_one (by positivity), Real.Gamma_one_half_eq]
      have hlhs : (((1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((1 : ℕ) : ℝ) / 2) =
          Real.sqrt (1 / (2 * Real.exp 1)) := by
        push_cast; rw [← Real.sqrt_eq_rpow]
      have hrhs : (1 / 2 : ℝ) * Real.sqrt π = Real.sqrt (π / 4) := by
        rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        ring
      rw [hlhs, hrhs]
      refine Real.sqrt_le_sqrt ?_
      have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : 1 / (2 * Real.exp 1) ≤ (1 : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [Real.pi_gt_three]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2) with rfl | hd3
      · have harg : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
        rw [harg, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
        push_cast
        have hexp1 : (2 : ℝ) / 2 = 1 := by norm_num
        rw [hexp1, Real.rpow_one]
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        rw [div_le_one (by positivity)]
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
        have ihm := ih m (by omega) hm1
        set a : ℝ := ((m + 2 : ℕ) : ℝ) / 2
        have ha_pos : 0 < a := by positivity
        have harg : (((m + 2 : ℕ) : ℝ) / 2 + 1) = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
        have ha_eq : ((m : ℝ) / 2 + 1) = a := by simp only [a]; push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity), ha_eq]
        rw [ha_eq] at ihm
        have h1p_le : (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ Real.exp 1 := by
          have hexp_le : 1 + 2 / (m : ℝ) ≤ Real.exp (2 / (m : ℝ)) := by
            linarith [Real.add_one_le_exp (2 / (m : ℝ))]
          calc (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2)
              ≤ (Real.exp (2 / (m : ℝ))) ^ ((m : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hexp_le (by positivity)
            _ = Real.exp 1 := by
                rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                congr 1
                field_simp [hm0.ne']
        have hstep :
            (((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((m + 2 : ℕ) : ℝ) / 2) ≤
              a * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2)) := by
          have hexp_split : (((m + 2 : ℕ) : ℝ) / 2) = 1 + (m : ℝ) / 2 := by push_cast; ring
          rw [hexp_split, Real.rpow_add (by positivity), Real.rpow_one]
          have hbase_split : (((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) =
              ((m : ℝ) / (2 * Real.exp 1)) * (1 + 2 / (m : ℝ)) := by
            push_cast
            field_simp [hm0.ne', (Real.exp_pos 1).ne']
          have hfac_a : (((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) = a * (Real.exp 1)⁻¹ := by
            simp only [a]
            ring
          conv_lhs =>
            arg 1
            rw [hfac_a]
          conv_lhs =>
            arg 2
            rw [hbase_split, Real.mul_rpow (by positivity) (by positivity)]
          calc a * (Real.exp 1)⁻¹ *
                (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2) *
                  (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2))
              = a * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2)) *
                  ((Real.exp 1)⁻¹ * (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2)) := by ring
            _ ≤ a * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2)) *
                  ((Real.exp 1)⁻¹ * Real.exp 1) := by
                gcongr
            _ = a * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2)) := by
                rw [inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one]
        exact le_trans hstep (mul_le_mul_of_nonneg_left ihm ha_pos.le)

/-- Upper bound `ω_d ≤ (2 π e / d)^{d / 2}` across all `d ≥ 1` . -/
theorem omega_n_le_stirling {d : ℕ} (hd : 1 ≤ d) :
    omega_n d ≤ (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [omega_n_eq_pi_rpow]
  calc π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)
      ≤ π ^ ((d : ℝ) / 2) / (((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (gamma_half_add_one_ge_stirling hd)
    _ = (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
        rw [← Real.div_rpow Real.pi_pos.le (by positivity)]
        congr 1
        field_simp [hd0.ne', (Real.exp_pos 1).ne']

/-- Upper Gamma bound `Γ(d / 2 + 1) ≤ 3 √d (d / (2e))^{d / 2}` across all `d ≥ 1`. -/
theorem gamma_half_add_one_le_three_sqrt_mul_stirling {d : ℕ} (hd : 1 ≤ d) :
    Real.Gamma ((d : ℝ) / 2 + 1) ≤
      3 * Real.sqrt (d : ℝ) * ((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have harg : ((1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 := by norm_num
      rw [harg, Real.Gamma_add_one (by positivity), Real.Gamma_one_half_eq]
      push_cast
      rw [Real.sqrt_one, mul_one, ← Real.sqrt_eq_rpow]
      have hlhs_le1 : (1 / 2 : ℝ) * Real.sqrt π ≤ 1 := by
        have hpi : Real.sqrt π ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
        linarith
      have hrhs_ge1 : 1 ≤ 3 * Real.sqrt (1 / (2 * Real.exp 1)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
          one_le_div (Real.sqrt_pos.mpr (by positivity))]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        refine Real.sqrt_le_sqrt ?_
        linarith [exp_one_lt_four_aux]
      exact le_trans hlhs_le1 hrhs_ge1
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2) with rfl | hd3
      · have harg : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
        rw [harg, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
        push_cast
        have hexp1 : (2 : ℝ) / 2 = 1 := by norm_num
        rw [hexp1, Real.rpow_one]
        have hrw : 3 * Real.sqrt 2 * (2 / (2 * Real.exp 1)) = 3 * Real.sqrt 2 / Real.exp 1 := by
          field_simp [(Real.exp_pos 1).ne']
        rw [hrw, one_le_div (Real.exp_pos 1)]
        have h4_le : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
          have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
        linarith [exp_one_lt_four_aux]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
        have ihm := ih m (by omega) hm1
        set a : ℝ := ((m + 2 : ℕ) : ℝ) / 2
        have ha_pos : 0 < a := by positivity
        have harg : (((m + 2 : ℕ) : ℝ) / 2 + 1) = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
        have ha_eq : ((m : ℝ) / 2 + 1) = a := by simp only [a]; push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity), ha_eq]
        rw [ha_eq] at ihm
        -- Trapezoidal exponential bound `e ≤ (1 + 2 / m)^{(m + 1) / 2}` via `u = 1 / (m + 1)`.
        set u : ℝ := 1 / ((m : ℝ) + 1)
        have hu_pos : 0 < u := by positivity
        have hu_lt1 : u < 1 := by
          simp only [u]
          rw [div_lt_one (by positivity)]
          linarith
        let ψ : ℝ → ℝ := fun t => (1 + t) * Real.exp (-2 * t) - (1 - t)
        have hψ_deriv : ∀ t ∈ Set.Icc 0 u,
            HasDerivAt ψ (1 - (1 + 2 * t) * Real.exp (-2 * t)) t := by
          intro t _
          have hd1 : HasDerivAt (fun s => 1 + s) 1 t := by
            simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
          have hd_lin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
            simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
          have hd_exp : HasDerivAt (fun s => Real.exp (-2 * s))
              (Real.exp (-2 * t) * (-2)) t := hd_lin.exp
          have hd_sub : HasDerivAt (fun s => 1 - s) (-1) t := by
            simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
          convert (hd1.mul hd_exp).sub hd_sub using 1
          ring
        have hψ_nn : ∀ t ∈ interior (Set.Icc 0 u), 0 ≤ 1 - (1 + 2 * t) * Real.exp (-2 * t) := by
          intro t _
          have h12t : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
          have hmul := mul_le_mul_of_nonneg_right h12t (Real.exp_pos (-2 * t)).le
          have hexp0 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          linarith
        have hψ_mono : MonotoneOn ψ (Set.Icc 0 u) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
            (fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hψ_deriv t (interior_subset ht)).hasDerivWithinAt) hψ_nn
        have hψ_le : ψ 0 ≤ ψ u := hψ_mono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        have hexp_2u_le : Real.exp (2 * u) ≤ 1 + 2 / (m : ℝ) := by
          have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu_lt1
          have hineq : 1 - u ≤ (1 + u) * Real.exp (-2 * u) := by
            rw [hψ0] at hψ_le
            dsimp only [ψ] at hψ_le
            linarith
          have hmul_exp := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (2 * u)).le
          have hrhs_cancel : (1 + u) * Real.exp (-2 * u) * Real.exp (2 * u) = 1 + u := by
            have he0 : (-2 * u) + (2 * u) = 0 := by ring
            rw [mul_assoc, ← Real.exp_add, he0, Real.exp_zero, mul_one]
          rw [hrhs_cancel] at hmul_exp
          have hquot_eq : (1 + u) / (1 - u) = 1 + 2 / (m : ℝ) := by
            have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
            simp only [u]
            field_simp [hm0.ne', hm1_ne]
            ring
          rw [← hquot_eq, le_div_iff₀ h1mu_pos, mul_comm]
          exact hmul_exp
        have he_le_rpow : Real.exp 1 ≤ (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2) := by
          calc Real.exp 1
              = (Real.exp (2 * u)) ^ (((m : ℝ) + 1) / 2) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
                congr 1
                simp only [u]
                have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hm1_ne]
            _ ≤ (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2) :=
                Real.rpow_le_rpow (Real.exp_pos _).le hexp_2u_le (by positivity)
        have hstep_g :
            a * (Real.sqrt (m : ℝ) * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2))) ≤
              Real.sqrt ((m + 2 : ℕ) : ℝ) *
                ((((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((m + 2 : ℕ) : ℝ) / 2)) := by
          have hsqrt_rel : Real.sqrt ((m + 2 : ℕ) : ℝ) =
              Real.sqrt (m : ℝ) * (1 + 2 / (m : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hm0.le]
            congr 1
            push_cast
            field_simp [hm0.ne']
          have hexp_split : (((m + 2 : ℕ) : ℝ) / 2) = 1 + (m : ℝ) / 2 := by push_cast; ring
          have hbase_split : (((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) =
              ((m : ℝ) / (2 * Real.exp 1)) * (1 + 2 / (m : ℝ)) := by
            push_cast
            field_simp [hm0.ne', (Real.exp_pos 1).ne']
          have hfac_a : (((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) = a * (Real.exp 1)⁻¹ := by
            simp only [a]; ring
          rw [hsqrt_rel, hexp_split, Real.rpow_add (by positivity), Real.rpow_one]
          conv_rhs =>
            arg 2
            arg 1
            rw [hfac_a]
          conv_rhs =>
            arg 2
            arg 2
            rw [hbase_split, Real.mul_rpow (by positivity) (by positivity)]
          have hrpow_combine :
              (1 + 2 / (m : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2) =
                (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; ring
          have h1_le_prod : 1 ≤ (Real.exp 1)⁻¹ * (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2) := by
            conv_lhs => rw [← inv_mul_cancel₀ (Real.exp_pos 1).ne']
            exact mul_le_mul_of_nonneg_left he_le_rpow (inv_nonneg.mpr (Real.exp_pos 1).le)
          calc a * (Real.sqrt (m : ℝ) * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2)))
              = a * (Real.sqrt (m : ℝ) * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2))) * 1 :=
                (mul_one _).symm
            _ ≤ a * (Real.sqrt (m : ℝ) * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2))) *
                  ((Real.exp 1)⁻¹ * (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2)) :=
                mul_le_mul_of_nonneg_left h1_le_prod (by positivity)
            _ = Real.sqrt (m : ℝ) * (1 + 2 / (m : ℝ)) ^ ((1 : ℝ) / 2) *
                  (a * (Real.exp 1)⁻¹ *
                    (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2) *
                      (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2))) := by
                rw [← hrpow_combine]
                ring
        calc a * Real.Gamma a
            ≤ a * (3 * Real.sqrt (m : ℝ) * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left ihm ha_pos.le
          _ = 3 * (a * (Real.sqrt (m : ℝ) * (((m : ℝ) / (2 * Real.exp 1)) ^ ((m : ℝ) / 2)))) := by
              ring
          _ ≤ 3 * (Real.sqrt ((m + 2 : ℕ) : ℝ) *
                ((((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((m + 2 : ℕ) : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hstep_g (by norm_num)
          _ = 3 * Real.sqrt ((m + 2 : ℕ) : ℝ) *
                ((((m + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((m + 2 : ℕ) : ℝ) / 2)) := by
              ring

/-- Lower Stirling bound `(1 / (3 √d)) (2 π e / d)^{d / 2} ≤ ω_d` across all `d ≥ 1`. -/
theorem omega_n_ge_stirling {d : ℕ} (hd : 1 ≤ d) :
    (1 / (3 * Real.sqrt (d : ℝ))) * (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ omega_n d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [omega_n_eq_pi_rpow]
  calc (1 / (3 * Real.sqrt (d : ℝ))) * (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2)
      = π ^ ((d : ℝ) / 2) /
          (3 * Real.sqrt (d : ℝ) * ((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2)) := by
        have hrew : (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) =
            π ^ ((d : ℝ) / 2) / (((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2)) := by
          rw [← Real.div_rpow Real.pi_pos.le (by positivity)]
          congr 1
          field_simp [hd0.ne', (Real.exp_pos 1).ne']
        rw [hrew]
        field_simp [(Real.sqrt_pos.mpr hd0).ne']
    _ ≤ π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
        div_le_div_of_nonneg_left (by positivity) hG_pos
          (gamma_half_add_one_le_three_sqrt_mul_stirling hd)

/-- **Macroscopic Discrete Ball Volume Lower Bound:**
For all `d ≥ 1` and `k ≥ d³`,
`e^{-1} ω_d k^{d / 2} ≤ |B_k^d|` AND `(e^{-1} / (3 √d)) (2 π e k / d)^{d / 2} ≤ |B_k^d|`. -/
theorem macroscopic_card_discreteEuclidBall_ge {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 3 ≤ k) :
    Real.exp (-1) * omega_n d * (k : ℝ) ^ ((d : ℝ) / 2) ≤
        ((discreteEuclidBall d k).card : ℝ) ∧
      (Real.exp (-1) / (3 * Real.sqrt (d : ℝ))) *
          (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2) ≤
        ((discreteEuclidBall d k).card : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk_real : (d : ℝ) ^ 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_real
  have hsqrt_k_ge : (d : ℝ) * Real.sqrt (d : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hsq : ((d : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hd0.le]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) * Real.sqrt (d : ℝ)), hsq]
    exact Real.sqrt_le_sqrt hk_real
  have hR_lt : Real.sqrt (d : ℝ) / 2 < Real.sqrt (k : ℝ) := by
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
    nlinarith
  -- Step 1: `(1 - 1 / (2d))^d ≥ e^{-1}` via `(1 - u)(1 + 2u) = 1 + u(1 - 2u) ≥ 1` at `u = 1 / (2d)`.
  have hexp_m1_le : Real.exp (-1) ≤ (1 - 1 / (2 * (d : ℝ))) ^ d := by
    set u : ℝ := 1 / (2 * (d : ℝ))
    have hu_pos : 0 < u := by positivity
    have hu_le_half : u ≤ 1 / 2 := by
      simp only [u]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hprod_ge1 : 1 ≤ (1 - u) * Real.exp (2 * u) := by
      have hlin : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
      have hquad : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
      exact le_trans hquad (mul_le_mul_of_nonneg_left hlin (by linarith))
    have hexp_step : Real.exp (-2 * u) ≤ 1 - u := by
      have hmul := mul_le_mul_of_nonneg_right hprod_ge1 (Real.exp_pos (-2 * u)).le
      have hrhs : (1 - u) * Real.exp (2 * u) * Real.exp (-2 * u) = 1 - u := by
        have he0 : (2 * u) + (-2 * u) = 0 := by ring
        rw [mul_assoc, ← Real.exp_add, he0, Real.exp_zero, mul_one]
      linarith
    calc Real.exp (-1)
        = (Real.exp (-2 * u)) ^ d := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [u]
          field_simp [hd0.ne']
      _ ≤ (1 - 1 / (2 * (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_step d
  -- Step 2: `(√k - √d / 2)^d ≥ k^{d / 2} (1 - 1 / (2d))^d ≥ e^{-1} k^{d / 2}`.
  have hsub_ge :
      Real.sqrt (k : ℝ) * (1 - 1 / (2 * (d : ℝ))) ≤ Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2 := by
    have hdiv_le : Real.sqrt (d : ℝ) / (2 * Real.sqrt (k : ℝ)) ≤ 1 / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hd0]
    have hrew : Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2 =
        Real.sqrt (k : ℝ) * (1 - Real.sqrt (d : ℝ) / (2 * Real.sqrt (k : ℝ))) := by
      field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    linarith
  have hpow_ge :
      Real.exp (-1) * (k : ℝ) ^ ((d : ℝ) / 2) ≤ (Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2) ^ d := by
    have hsqrt_pow : (Real.sqrt (k : ℝ)) ^ d = (k : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      ring_nf
    have h1m_nn : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
      have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    calc Real.exp (-1) * (k : ℝ) ^ ((d : ℝ) / 2)
        ≤ (1 - 1 / (2 * (d : ℝ))) ^ d * (Real.sqrt (k : ℝ)) ^ d := by
          rw [hsqrt_pow]
          exact mul_le_mul_of_nonneg_right hexp_m1_le (by positivity)
      _ = (Real.sqrt (k : ℝ) * (1 - 1 / (2 * (d : ℝ)))) ^ d := by rw [mul_comm, ← mul_pow]
      _ ≤ (Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2) ^ d :=
          pow_le_pow_left₀ (by positivity) hsub_ge d
  have hpart1 :
      Real.exp (-1) * omega_n d * (k : ℝ) ^ ((d : ℝ) / 2) ≤
        ((discreteEuclidBall d k).card : ℝ) := by
    calc Real.exp (-1) * omega_n d * (k : ℝ) ^ ((d : ℝ) / 2)
        = omega_n d * (Real.exp (-1) * (k : ℝ) ^ ((d : ℝ) / 2)) := by ring
      _ ≤ omega_n d * (Real.sqrt (k : ℝ) - Real.sqrt (d : ℝ) / 2) ^ d :=
          mul_le_mul_of_nonneg_left hpow_ge (omega_n_pos d).le
      _ ≤ ((discreteEuclidBall d k).card : ℝ) :=
          omega_n_mul_sub_pow_le_card_discreteEuclidBall hd hR_lt
  have hpart2 :
      (Real.exp (-1) / (3 * Real.sqrt (d : ℝ))) *
          (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2) ≤
        ((discreteEuclidBall d k).card : ℝ) := by
    have hrpow_mul :
        (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2) =
          (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) hk_pos.le]
      congr 1; ring
    calc (Real.exp (-1) / (3 * Real.sqrt (d : ℝ))) *
            (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2)
        = Real.exp (-1) *
            ((1 / (3 * Real.sqrt (d : ℝ))) * (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2)) *
            (k : ℝ) ^ ((d : ℝ) / 2) := by
          rw [← hrpow_mul]; ring
      _ ≤ Real.exp (-1) * omega_n d * (k : ℝ) ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (omega_n_ge_stirling hd) (Real.exp_pos _).le)
            (by positivity)
      _ ≤ ((discreteEuclidBall d k).card : ℝ) := hpart1
  exact ⟨hpart1, hpart2⟩

/-! ### 2.3. `2^m` Cardinality-Doubling Strong `(ℓ¹, ℓ¹)` Bound (Small/Medium Scale Engine) -/

/-- Discrete Euclidean ball average `ℳ_{√k, ℤ^d} f(x) = |B_k^d|⁻¹ ∑_{z ∈ B_k^d} |f(x - z)|`. -/
noncomputable def discreteEuclidBallAvg (d k : ℕ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ℝ :=
  (1 / ((discreteEuclidBall d k).card : ℝ)) *
    ∑ z ∈ discreteEuclidBall d k, |f (x - z)|

theorem discreteEuclidBallAvg_nonneg (d k : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    0 ≤ discreteEuclidBallAvg d k f x := by
  unfold discreteEuclidBallAvg
  have hsum : 0 ≤ ∑ z ∈ discreteEuclidBall d k, |f (x - z)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  positivity

private lemma ennreal_tsum_finsetSum {ι α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ι → ENNReal) :
    (∑' x : ι, ∑ a ∈ s, g a x) = ∑ a ∈ s, ∑' x : ι, g a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-- Exact `ℓ¹(ℤ^d)` norm conservation for single-scale discrete Euclidean ball averages:
`∑' x, ℳ_{√k, ℤ^d} f(x) = ∑' x, ‖f x‖ₑ`. -/
theorem tsum_discreteEuclidBallAvg (d k : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ), ENNReal.ofReal (discreteEuclidBallAvg d k f x)) =
      ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  have hcpos : (0 : ℝ) < (discreteEuclidBall d k).card := by
    exact_mod_cast card_discreteEuclidBall_pos d k
  have hpoint : ∀ x : (Fin d → ℤ),
      ENNReal.ofReal (discreteEuclidBallAvg d k f x) =
        ENNReal.ofReal (1 / ((discreteEuclidBall d k).card : ℝ)) *
          ∑ z ∈ discreteEuclidBall d k, ‖f (x - z)‖ₑ := by
    intro x
    unfold discreteEuclidBallAvg
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
  simp_rw [hpoint]
  rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
  have hshift : ∀ z : (Fin d → ℤ),
      (∑' x : (Fin d → ℤ), ‖f (x - z)‖ₑ) = ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
    fun z => (Equiv.subRight z).tsum_eq (fun y => ‖f y‖ₑ)
  simp_rw [hshift]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    one_div_mul_cancel hcpos.ne', ENNReal.ofReal_one, one_mul]

/-- Pointwise `2^m` cardinality-doubling comparison (`Niksiński 2026, Lemma 8.1, p. 37`):
if `k ≤ k_star` lie in the same dyadic cardinality bucket `⌊log_2 |B_k^d|⌋ = ⌊log_2 |B_{k_star}^d|⌋`,
then `ℳ_{√k, ℤ^d} f(x) ≤ 2 ℳ_{√{k_star}, ℤ^d} f(x)` pointwise on `ℤ^d`. -/
theorem discreteEuclidBallAvg_le_two_mul_of_same_bucket {d k k_star : ℕ} (hle : k ≤ k_star)
    (hbucket : Nat.log 2 (discreteEuclidBall d k).card =
      Nat.log 2 (discreteEuclidBall d k_star).card)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteEuclidBallAvg d k f x ≤ 2 * discreteEuclidBallAvg d k_star f x := by
  set m := Nat.log 2 (discreteEuclidBall d k).card
  have hpow_k : 2 ^ m ≤ (discreteEuclidBall d k).card :=
    Nat.pow_log_le_self 2 (card_discreteEuclidBall_pos d k).ne'
  have hpow_ks : (discreteEuclidBall d k_star).card < 2 ^ (m + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (discreteEuclidBall d k_star).card
    rwa [Nat.succ_eq_add_one, ← hbucket] at hlt
  have hcard_le :
      ((discreteEuclidBall d k_star).card : ℝ) ≤ 2 * ((discreteEuclidBall d k).card : ℝ) := by
    have hnat : (discreteEuclidBall d k_star).card ≤ 2 * (discreteEuclidBall d k).card := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    exact_mod_cast hnat
  have hck : (0 : ℝ) < (discreteEuclidBall d k).card := by
    exact_mod_cast card_discreteEuclidBall_pos d k
  have hcks : (0 : ℝ) < (discreteEuclidBall d k_star).card := by
    exact_mod_cast card_discreteEuclidBall_pos d k_star
  have hinv :
      1 / ((discreteEuclidBall d k).card : ℝ) ≤
        2 * (1 / ((discreteEuclidBall d k_star).card : ℝ)) := by
    rw [one_div, mul_one_div, inv_eq_one_div, div_le_div_iff₀ hck hcks, one_mul]
    exact hcard_le
  have hsum_le :
      (∑ z ∈ discreteEuclidBall d k, |f (x - z)|) ≤
        ∑ z ∈ discreteEuclidBall d k_star, |f (x - z)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (discreteEuclidBall_mono hle)
      (fun _ _ _ => abs_nonneg _)
  unfold discreteEuclidBallAvg
  calc (1 / ((discreteEuclidBall d k).card : ℝ)) * ∑ z ∈ discreteEuclidBall d k, |f (x - z)|
      ≤ (2 * (1 / ((discreteEuclidBall d k_star).card : ℝ))) *
          ∑ z ∈ discreteEuclidBall d k_star, |f (x - z)| :=
        mul_le_mul hinv hsum_le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    _ = 2 * ((1 / ((discreteEuclidBall d k_star).card : ℝ)) *
          ∑ z ∈ discreteEuclidBall d k_star, |f (x - z)|) := by ring

/-- Active `2^m` cardinality-bucket indices `{⌊log_2 |B_k^d|⌋ : 0 ≤ k ≤ K_cut}`. -/
def activeEuclidBuckets (d K_cut : ℕ) : Finset ℕ :=
  (Finset.Iic K_cut).image (fun k => Nat.log 2 (discreteEuclidBall d k).card)

/-- Top `2^m` cardinality-bucket index `M_bucket = ⌊log_2 |B_{K_cut}^d|⌋` at cutoff `K_cut`. -/
def maxBucketIndex (d K_cut : ℕ) : ℕ :=
  Nat.log 2 (discreteEuclidBall d K_cut).card

theorem card_activeEuclidBuckets_le (d K_cut : ℕ) :
    (activeEuclidBuckets d K_cut).card ≤ maxBucketIndex d K_cut + 1 := by
  have hsub : activeEuclidBuckets d K_cut ⊆ Finset.Iic (maxBucketIndex d K_cut) := by
    intro m hm
    simp only [activeEuclidBuckets, Finset.mem_image, Finset.mem_Iic] at hm ⊢
    rcases hm with ⟨k, hk, rfl⟩
    exact Nat.log_mono_right (card_discreteEuclidBall_mono d hk)
  exact (Finset.card_le_card hsub).trans_eq (Nat.card_Iic _)

/-- **`2^m` Cardinality-Doubling Strong `(ℓ¹, ℓ¹)` Theorem:**
At any radius-squared cutoff `K_cut : ℕ`,
`∑' x, (⨆ k ≤ K_cut, ℳ_{√k, ℤ^d} f(x)) ≤ 2 * (activeEuclidBuckets d K_cut).card * ∑' x, ‖f x‖ₑ`
`≤ 2 * (maxBucketIndex d K_cut + 1) * ∑' x, ‖f x‖ₑ`. -/
theorem tsum_iSup_discreteEuclidBallAvg_le (d K_cut : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ),
        (⨆ k : ℕ, ⨆ _ : k ≤ K_cut, ENNReal.ofReal (discreteEuclidBallAvg d k f x))) ≤
      2 * ((activeEuclidBuckets d K_cut).card : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ∧
    (∑' x : (Fin d → ℤ),
        (⨆ k : ℕ, ⨆ _ : k ≤ K_cut, ENNReal.ofReal (discreteEuclidBallAvg d k f x))) ≤
      2 * ((maxBucketIndex d K_cut + 1 : ℕ) : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  let fiber : ℕ → Finset ℕ := fun m =>
    (Finset.Iic K_cut).filter (fun k => Nat.log 2 (discreteEuclidBall d k).card = m)
  have hne : ∀ m ∈ activeEuclidBuckets d K_cut, (fiber m).Nonempty := by
    intro m hm
    simp only [activeEuclidBuckets, Finset.mem_image] at hm
    rcases hm with ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  let kstar : ℕ → ℕ := fun m =>
    if hm : m ∈ activeEuclidBuckets d K_cut then (fiber m).max' (hne m hm) else 0
  have hkstar_spec : ∀ m ∈ activeEuclidBuckets d K_cut,
      kstar m ∈ fiber m ∧ ∀ k ∈ fiber m, k ≤ kstar m := by
    intro m hm
    simp only [kstar, hm, ↓reduceDIte]
    exact ⟨Finset.max'_mem (fiber m) (hne m hm), fun k hk => Finset.le_max' (fiber m) k hk⟩
  have hpt : ∀ x : (Fin d → ℤ),
      (⨆ k : ℕ, ⨆ _ : k ≤ K_cut, ENNReal.ofReal (discreteEuclidBallAvg d k f x)) ≤
        ∑ m ∈ activeEuclidBuckets d K_cut,
          2 * ENNReal.ofReal (discreteEuclidBallAvg d (kstar m) f x) := by
    intro x
    refine iSup₂_le (fun k hk => ?_)
    set m := Nat.log 2 (discreteEuclidBall d k).card
    have hm : m ∈ activeEuclidBuckets d K_cut :=
      Finset.mem_image.mpr ⟨k, Finset.mem_Iic.mpr hk, rfl⟩
    have hk_fib : k ∈ fiber m := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hk, rfl⟩
    have hks_mem : kstar m ∈ fiber m := (hkstar_spec m hm).1
    have hk_le_ks : k ≤ kstar m := (hkstar_spec m hm).2 k hk_fib
    have hlog_ks : Nat.log 2 (discreteEuclidBall d (kstar m)).card = m :=
      (Finset.mem_filter.mp hks_mem).2
    have havg := discreteEuclidBallAvg_le_two_mul_of_same_bucket hk_le_ks hlog_ks.symm f x
    have henn :
        ENNReal.ofReal (discreteEuclidBallAvg d k f x) ≤
          2 * ENNReal.ofReal (discreteEuclidBallAvg d (kstar m) f x) := by
      calc ENNReal.ofReal (discreteEuclidBallAvg d k f x)
          ≤ ENNReal.ofReal (2 * discreteEuclidBallAvg d (kstar m) f x) :=
            ENNReal.ofReal_le_ofReal havg
        _ = 2 * ENNReal.ofReal (discreteEuclidBallAvg d (kstar m) f x) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact le_trans henn
      (Finset.single_le_sum
        (f := fun b : ℕ => 2 * ENNReal.ofReal (discreteEuclidBallAvg d (kstar b) f x))
        (fun _ _ => bot_le) hm)
  have hbound1 :
      (∑' x : (Fin d → ℤ),
          (⨆ k : ℕ, ⨆ _ : k ≤ K_cut, ENNReal.ofReal (discreteEuclidBallAvg d k f x))) ≤
        2 * ((activeEuclidBuckets d K_cut).card : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
    calc ∑' x : (Fin d → ℤ),
          (⨆ k : ℕ, ⨆ _ : k ≤ K_cut, ENNReal.ofReal (discreteEuclidBallAvg d k f x))
        ≤ ∑' x : (Fin d → ℤ),
            ∑ m ∈ activeEuclidBuckets d K_cut,
              2 * ENNReal.ofReal (discreteEuclidBallAvg d (kstar m) f x) :=
          tsum_le_tsum hpt
      _ = ∑ m ∈ activeEuclidBuckets d K_cut,
            2 * ∑' x : (Fin d → ℤ), ENNReal.ofReal (discreteEuclidBallAvg d (kstar m) f x) := by
          rw [ennreal_tsum_finsetSum]
          refine Finset.sum_congr rfl (fun m _ => ENNReal.tsum_mul_left)
      _ = ∑ _m ∈ activeEuclidBuckets d K_cut, 2 * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [tsum_discreteEuclidBallAvg]
      _ = 2 * ((activeEuclidBuckets d K_cut).card : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            mul_comm ((activeEuclidBuckets d K_cut).card : ENNReal) 2]
  have hcard_enn :
      ((activeEuclidBuckets d K_cut).card : ENNReal) ≤
        ((maxBucketIndex d K_cut + 1 : ℕ) : ENNReal) := by
    exact_mod_cast card_activeEuclidBuckets_le d K_cut
  exact ⟨hbound1, hbound1.trans (mul_le_mul' (mul_le_mul' le_rfl hcard_enn) le_rfl)⟩

/-- Explicit `O(d log(1 + d))` bound on `maxBucketIndex d (d²) + 1` :
for every `d ≥ 1`, `maxBucketIndex d (d²) + 1 ≤ 10 d log(1 + d)`. -/
theorem maxBucketIndex_sq_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    ((maxBucketIndex d (d ^ 2) + 1 : ℕ) : ℝ) ≤ 10 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hhalf_lt_log2 : (1 : ℝ) / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_half_lt_two_aux
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h1d_ge2 : (2 : ℝ) ≤ 1 + (d : ℝ) := by linarith
  have hlog1d_ge : Real.log 2 ≤ Real.log (1 + (d : ℝ)) := Real.log_le_log (by norm_num) h1d_ge2
  -- Outer volume bound at `k = d²`: `|B_{d²}^d| ≤ ((9 π e / 2) d)^{d / 2} ≤ (1 + d)^{4 d}`.
  have hrad_le : Real.sqrt ((d ^ 2 : ℕ) : ℝ) + Real.sqrt (d : ℝ) / 2 ≤ (3 / 2 : ℝ) * (d : ℝ) := by
    push_cast
    rw [Real.sqrt_sq hd0.le]
    have hsd_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      conv_rhs => rw [← Real.sqrt_sq hd0.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hcard_le_pow :
      ((discreteEuclidBall d (d ^ 2)).card : ℝ) ≤ (1 + (d : ℝ)) ^ (4 * d) := by
    have h1 := card_discreteEuclidBall_le_omega_n hd (d ^ 2)
    have h2 : omega_n d * (Real.sqrt ((d ^ 2 : ℕ) : ℝ) + Real.sqrt (d : ℝ) / 2) ^ d ≤
        (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) * ((3 / 2 : ℝ) * (d : ℝ)) ^ d :=
      mul_le_mul (omega_n_le_stirling hd)
        (pow_le_pow_left₀ (by positivity) hrad_le d) (by positivity) (by positivity)
    have h3 :
        (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) * ((3 / 2 : ℝ) * (d : ℝ)) ^ d =
          ((9 * π * Real.exp 1 / 2) * (d : ℝ)) ^ ((d : ℝ) / 2) := by
      have hrpow_sq : (((3 / 2 : ℝ) * (d : ℝ)) ^ d) =
          (((9 / 4 : ℝ) * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2)) := by
        set b : ℝ := (3 / 2 : ℝ) * (d : ℝ)
        have hbase : (9 / 4 : ℝ) * (d : ℝ) ^ 2 = b ^ (2 : ℕ) := by simp only [b]; ring
        rw [hbase, ← Real.rpow_natCast b d, ← Real.rpow_natCast b 2,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hrpow_sq, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hd0.ne']
      ring
    set t := 1 + (d : ℝ)
    have h72 : (9 * π * Real.exp 1 / 2) * (d : ℝ) ≤ t ^ (8 : ℕ) := by
      have hcoef : 9 * π * Real.exp 1 / 2 ≤ 72 := by
        nlinarith [Real.pi_le_four, exp_one_lt_four_aux, Real.pi_pos, Real.exp_pos 1]
      have ht7 : (128 : ℝ) ≤ t ^ 7 := by
        calc (128 : ℝ) = 2 ^ 7 := by norm_num
          _ ≤ t ^ 7 := pow_le_pow_left₀ (by norm_num) h1d_ge2 7
      calc (9 * π * Real.exp 1 / 2) * (d : ℝ)
          ≤ 72 * t := by simp only [t]; nlinarith
        _ ≤ 128 * t := by linarith
        _ ≤ t ^ 7 * t := mul_le_mul_of_nonneg_right ht7 (by positivity)
        _ = t ^ 8 := by ring
    calc ((discreteEuclidBall d (d ^ 2)).card : ℝ)
        ≤ ((9 * π * Real.exp 1 / 2) * (d : ℝ)) ^ ((d : ℝ) / 2) :=
          le_trans h1 (h2.trans_eq h3)
      _ ≤ (t ^ (8 : ℕ)) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h72 (by positivity)
      _ = t ^ (4 * d) := by
          rw [← Real.rpow_natCast t 8, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast t (4 * d)]
          congr 1; push_cast; ring
  set M := maxBucketIndex d (d ^ 2)
  have h2M_le : (2 : ℝ) ^ M ≤ (1 + (d : ℝ)) ^ (4 * d) := by
    have hnat : 2 ^ M ≤ (discreteEuclidBall d (d ^ 2)).card :=
      Nat.pow_log_le_self 2 (card_discreteEuclidBall_pos d (d ^ 2)).ne'
    exact le_trans (by exact_mod_cast hnat) hcard_le_pow
  have hlog_le : (M : ℝ) * Real.log 2 ≤ 4 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have hl := Real.log_le_log (by positivity) h2M_le
    simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
    exact hl
  have hM_le : (M : ℝ) ≤ 8 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hone_le : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have : (1 : ℝ) / 2 < Real.log (1 + (d : ℝ)) := lt_of_lt_of_le hhalf_lt_log2 hlog1d_ge
    nlinarith
  push_cast
  linarith

/-- Explicit `O(d log(1 + d))` bound on `maxBucketIndex d (d³) + 1` :
for every `d ≥ 1`, `maxBucketIndex d (d³) + 1 ≤ 11 d log(1 + d)`. -/
theorem maxBucketIndex_cube_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    ((maxBucketIndex d (d ^ 3) + 1 : ℕ) : ℝ) ≤ 11 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hhalf_lt_log2 : (1 : ℝ) / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_half_lt_two_aux
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h1d_ge2 : (2 : ℝ) ≤ 1 + (d : ℝ) := by linarith
  have hlog1d_ge : Real.log 2 ≤ Real.log (1 + (d : ℝ)) := Real.log_le_log (by norm_num) h1d_ge2
  -- Outer volume bound at `k = d³`: `|B_{d³}^d| ≤ ((9 π e / 2) d²)^{d / 2} ≤ (1 + d)^{(9/2) d}`.
  have hrad_le :
      Real.sqrt ((d ^ 3 : ℕ) : ℝ) + Real.sqrt (d : ℝ) / 2 ≤
        (3 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ) := by
    push_cast
    have hscube : Real.sqrt ((d : ℝ) ^ 3) = (d : ℝ) * Real.sqrt (d : ℝ) := by
      have hsplit : (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * (d : ℝ) := by ring
      rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_sq hd0.le]
    rw [hscube]
    nlinarith [Real.sqrt_pos.mpr hd0]
  have hcard_le_pow :
      ((discreteEuclidBall d (d ^ 3)).card : ℝ) ≤ (1 + (d : ℝ)) ^ ((9 : ℝ) / 2 * (d : ℝ)) := by
    have h1 := card_discreteEuclidBall_le_omega_n hd (d ^ 3)
    have h2 : omega_n d * (Real.sqrt ((d ^ 3 : ℕ) : ℝ) + Real.sqrt (d : ℝ) / 2) ^ d ≤
        (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) *
          ((3 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)) ^ d :=
      mul_le_mul (omega_n_le_stirling hd)
        (pow_le_pow_left₀ (by positivity) hrad_le d) (by positivity) (by positivity)
    have h3 :
        (2 * π * Real.exp 1 / (d : ℝ)) ^ ((d : ℝ) / 2) *
            ((3 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)) ^ d =
          ((9 * π * Real.exp 1 / 2) * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) := by
      have hrpow_cube : (((3 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)) ^ d) =
          (((9 / 4 : ℝ) * (d : ℝ) ^ 3) ^ ((d : ℝ) / 2)) := by
        set b : ℝ := (3 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)
        have hbase : (9 / 4 : ℝ) * (d : ℝ) ^ 3 = b ^ (2 : ℕ) := by
          simp only [b]; rw [mul_pow, mul_pow, Real.sq_sqrt hd0.le]; ring
        rw [hbase, ← Real.rpow_natCast b d, ← Real.rpow_natCast b 2,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hrpow_cube, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hd0.ne']
      ring
    set t := 1 + (d : ℝ)
    have h72 : (9 * π * Real.exp 1 / 2) * (d : ℝ) ^ 2 ≤ t ^ (9 : ℕ) := by
      have hcoef : 9 * π * Real.exp 1 / 2 ≤ 72 := by
        nlinarith [Real.pi_le_four, exp_one_lt_four_aux, Real.pi_pos, Real.exp_pos 1]
      have ht7 : (128 : ℝ) ≤ t ^ 7 := by
        calc (128 : ℝ) = 2 ^ 7 := by norm_num
          _ ≤ t ^ 7 := pow_le_pow_left₀ (by norm_num) h1d_ge2 7
      have hd2_le_t2 : (d : ℝ) ^ 2 ≤ t ^ 2 := by simp only [t]; nlinarith
      calc (9 * π * Real.exp 1 / 2) * (d : ℝ) ^ 2
          ≤ 72 * t ^ 2 := mul_le_mul hcoef hd2_le_t2 (by positivity) (by norm_num)
        _ ≤ 128 * t ^ 2 := by nlinarith
        _ ≤ t ^ 7 * t ^ 2 := mul_le_mul_of_nonneg_right ht7 (by positivity)
        _ = t ^ 9 := by ring
    calc ((discreteEuclidBall d (d ^ 3)).card : ℝ)
        ≤ ((9 * π * Real.exp 1 / 2) * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) :=
          le_trans h1 (h2.trans_eq h3)
      _ ≤ (t ^ (9 : ℕ)) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h72 (by positivity)
      _ = t ^ ((9 : ℝ) / 2 * (d : ℝ)) := by
          rw [← Real.rpow_natCast t 9, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  set M := maxBucketIndex d (d ^ 3)
  have h2M_le : (2 : ℝ) ^ M ≤ (1 + (d : ℝ)) ^ ((9 : ℝ) / 2 * (d : ℝ)) := by
    have hnat : 2 ^ M ≤ (discreteEuclidBall d (d ^ 3)).card :=
      Nat.pow_log_le_self 2 (card_discreteEuclidBall_pos d (d ^ 3)).ne'
    exact le_trans (by exact_mod_cast hnat) hcard_le_pow
  have hlog_le : (M : ℝ) * Real.log 2 ≤ (9 : ℝ) / 2 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have hl := Real.log_le_log (by positivity) h2M_le
    rw [Real.log_pow, Real.log_rpow (by positivity)] at hl
    simpa [mul_assoc] using hl
  have hM_le : (M : ℝ) ≤ 9 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hone_le : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have : (1 : ℝ) / 2 < Real.log (1 + (d : ℝ)) := lt_of_lt_of_le hhalf_lt_log2 hlog1d_ge
    nlinarith
  push_cast
  linarith

/-- Unconditional `O(log(1 + d))` strong `(ℓ¹, ℓ¹)` bound on small dyadic discrete Euclidean ball
scales `2^m ≤ d^{3/2}` (equivalently `(2^m)² ≤ d³`):
`∑' x, (⨆_{(2^m)² ≤ d³} ℳ_{2^m, ℤ^d} f(x)) ≤ 5 log(1 + d) ∑' x, ‖f x‖ₑ`. -/
theorem tsum_small_dyadic_discreteEuclidBallAvg_le {d : ℕ} (hd : 1 ≤ d)
    (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ),
        (⨆ m : ℕ, ⨆ _ : (2 ^ m) ^ 2 ≤ d ^ 3,
          ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x))) ≤
      ENNReal.ofReal (5 * Real.log (1 + (d : ℝ))) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hhalf_lt_log2 : (1 : ℝ) / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_half_lt_two_aux
  have hlog2_pos : 0 < Real.log 2 := by linarith
  set M := ⌊((3 : ℝ) / 2) * Real.log (d : ℝ) / Real.log 2⌋₊
  have hmem : ∀ m : ℕ, (2 ^ m) ^ 2 ≤ d ^ 3 → m ∈ Finset.Iic M := by
    intro m hm
    rw [Finset.mem_Iic]
    have hpow : ((2 : ℝ) ^ m) ^ 2 ≤ (d : ℝ) ^ 3 := by exact_mod_cast hm
    have hl := Real.log_le_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_ofNat] at hl
    refine Nat.le_floor ((le_div_iff₀ hlog2_pos).mpr ?_)
    linarith
  have hpt : ∀ x : (Fin d → ℤ),
      (⨆ m : ℕ, ⨆ _ : (2 ^ m) ^ 2 ≤ d ^ 3,
        ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x)) ≤
        ∑ m ∈ Finset.Iic M, ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x) := by
    intro x
    refine iSup₂_le (fun m hm => ?_)
    exact Finset.single_le_sum
      (f := fun j : ℕ => ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ j) ^ 2) f x))
      (fun _ _ => bot_le) (hmem m hm)
  have hM_le : ((M + 1 : ℕ) : ENNReal) ≤ ENNReal.ofReal (5 * Real.log (1 + (d : ℝ))) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have hfl : (M : ℝ) ≤ ((3 : ℝ) / 2) * Real.log (d : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hd1)) hlog2_pos.le)
    have hlog_d_le : Real.log (d : ℝ) ≤ Real.log (1 + (d : ℝ)) :=
      Real.log_le_log hd0 (by linarith)
    have hlog1d_ge : (1 : ℝ) / 2 < Real.log (1 + (d : ℝ)) :=
      lt_of_lt_of_le hhalf_lt_log2 (Real.log_le_log (by norm_num) (by linarith))
    have hdiv_le : ((3 : ℝ) / 2) * Real.log (d : ℝ) / Real.log 2 ≤
        3 * Real.log (1 + (d : ℝ)) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [Real.log_nonneg hd1]
    linarith
  calc ∑' x : (Fin d → ℤ),
        (⨆ m : ℕ, ⨆ _ : (2 ^ m) ^ 2 ≤ d ^ 3,
          ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x))
      ≤ ∑' x : (Fin d → ℤ),
          ∑ m ∈ Finset.Iic M, ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x) :=
        tsum_le_tsum hpt
    _ = ∑ m ∈ Finset.Iic M,
          ∑' x : (Fin d → ℤ), ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x) :=
        ennreal_tsum_finsetSum _ _
    _ = ∑ _m ∈ Finset.Iic M, ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        refine Finset.sum_congr rfl (fun m _ => tsum_discreteEuclidBallAvg d ((2 ^ m) ^ 2) f)
    _ = ((M + 1 : ℕ) : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        rw [Finset.sum_const, Nat.card_Iic M, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (5 * Real.log (1 + (d : ℝ))) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
        mul_le_mul' hM_le le_rfl

/-! ## 3. Bessel Domination Algebra, Mesoscopic Corner Anisotropy, & Weak-`(1, 1)` Synthesis -/

/-! ### 3.1. `k = 1` Discrete Heat Domination, Hypercube Corner Factorization, & Macroscopic Log-Sum -/

/-- Upper bound `I_0(x) ≤ exp(x² / 4)` for all `x : ℝ`. -/
theorem besselI_zero_le_exp_sq_div_four (x : ℝ) :
    besselI 0 x ≤ Real.exp (x ^ 2 / 4) := by
  unfold besselI
  have hsum_exp : Summable (fun n : ℕ => (x ^ 2 / 4) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (x ^ 2 / 4)
  have hterm : ∀ n : ℕ,
      (x / 2) ^ (0 + 2 * n) / ((n.factorial : ℝ) * ((0 + n).factorial : ℝ)) ≤
        (x ^ 2 / 4) ^ n / (n.factorial : ℝ) := by
    intro n
    simp only [Nat.zero_add]
    have hpow : (x / 2) ^ (2 * n) = (x ^ 2 / 4) ^ n := by
      rw [pow_mul]
      congr 1; ring
    rw [hpow]
    have hf1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hsq_nn : 0 ≤ (x ^ 2 / 4) ^ n := by positivity
    exact div_le_div_of_nonneg_left hsq_nn hf_pos (le_mul_of_one_le_right hf_pos.le hf1)
  have hexp_eq : (∑' n : ℕ, (x ^ 2 / 4) ^ n / (n.factorial : ℝ)) = Real.exp (x ^ 2 / 4) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congr_fun NormedSpace.exp_eq_tsum_div (x ^ 2 / 4)).symm
  exact ((summable_besselI_term 0 x).tsum_le_tsum hterm hsum_exp).trans_eq hexp_eq

/-- Upper bound `I_1(x) ≤ (x / 2) exp(x² / 4)` for all `x ≥ 0`. -/
theorem besselI_one_le_mul_exp_sq_div_four {x : ℝ} (hx : 0 ≤ x) :
    besselI 1 x ≤ (x / 2) * Real.exp (x ^ 2 / 4) := by
  unfold besselI
  have hsum_exp : Summable (fun n : ℕ => (x / 2) * ((x ^ 2 / 4) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (x ^ 2 / 4)).mul_left (x / 2)
  have hterm : ∀ n : ℕ,
      (x / 2) ^ (1 + 2 * n) / ((n.factorial : ℝ) * ((1 + n).factorial : ℝ)) ≤
        (x / 2) * ((x ^ 2 / 4) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hpow : (x / 2) ^ (1 + 2 * n) = (x / 2) * (x ^ 2 / 4) ^ n := by
      rw [pow_add, pow_one, pow_mul]
      congr 2; ring
    rw [hpow, mul_div_assoc]
    have hf1 : (1 : ℝ) ≤ ((1 + n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (1 + n)
    have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hf_pos (le_mul_of_one_le_right hf_pos.le hf1)
  have hexp_eq :
      (∑' n : ℕ, (x / 2) * ((x ^ 2 / 4) ^ n / (n.factorial : ℝ))) =
        (x / 2) * Real.exp (x ^ 2 / 4) := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
    congr 1
    exact (congr_fun NormedSpace.exp_eq_tsum_div (x ^ 2 / 4)).symm
  exact ((summable_besselI_term 1 x).tsum_le_tsum hterm hsum_exp).trans_eq hexp_eq

/-- **Unconditional `k = 1` Discrete Heat Domination Bound:**
For every `d ≥ 1` and every `z ∈ B_1^d` (`|B_1^d| = 2d + 1`), evaluating at `t = 1 / (2d)` gives
`1 / (2 e d) ≤ p_{1/(2d)}^{ℤ^d}(z)` and
`(1 / |B_1^d|) / p_{1/(2d)}^{ℤ^d}(z) ≤ 2 e d / (2d + 1) < e`. -/
theorem discreteEuclidBall_one_heat_domination {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℤ}
    (hz : z ∈ discreteEuclidBall d 1) :
    1 / (2 * Real.exp 1 * (d : ℝ)) ≤ discreteHeatKernel d (1 / (2 * (d : ℝ))) z ∧
      (1 / ((discreteEuclidBall d 1).card : ℝ)) /
          discreteHeatKernel d (1 / (2 * (d : ℝ))) z ≤
        (2 * Real.exp 1 * (d : ℝ)) / (2 * (d : ℝ) + 1) ∧
      (2 * Real.exp 1 * (d : ℝ)) / (2 * (d : ℝ) + 1) < Real.exp 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set t := 1 / (2 * (d : ℝ))
  have h2t : 2 * t = 1 / (d : ℝ) := by simp only [t]; field_simp [hd0.ne']
  have hk_ge : 1 / (2 * Real.exp 1 * (d : ℝ)) ≤ discreteHeatKernel d t z := by
    rw [discreteEuclidBall_one_eq, Finset.mem_insert, mem_latticeNeighbors_iff] at hz
    rcases hz with rfl | ⟨j₀, rfl | rfl⟩
    · -- Case `z = 0`: `p_t(0) ≥ e^{-1} ≥ 1 / (2 e d)`.
      have h0 : discreteHeat1D t 0 ≥ Real.exp (-(1 / (d : ℝ))) := by
        unfold discreteHeat1D
        rw [Int.natAbs_zero, h2t]
        have hexp : Real.exp (-2 * t) = Real.exp (-(1 / (d : ℝ))) := by rw [← h2t]; ring_nf
        rw [hexp]
        exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_besselI_zero (by positivity))
      have hprod : Real.exp (-1) ≤ discreteHeatKernel d t 0 := by
        unfold discreteHeatKernel
        calc Real.exp (-1)
            = ∏ _j : Fin d, Real.exp (-(1 / (d : ℝ))) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
              congr 1; field_simp [hd0.ne']
          _ ≤ ∏ j : Fin d, discreteHeat1D t ((0 : Fin d → ℤ) j) :=
              finset_prod_le_prod Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le)
                (fun _ _ => h0)
      have h12d : 1 / (2 * Real.exp 1 * (d : ℝ)) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        refine div_le_div_of_nonneg_left zero_le_one (Real.exp_pos 1) ?_
        nlinarith [Real.exp_pos 1]
      exact le_trans h12d hprod
    · -- Case `z = +e_{j₀}`: direct product evaluation.
      have hv :
          Function.update (0 : Fin d → ℤ) j₀ ((0 : Fin d → ℤ) j₀ + 1) =
            Function.update (0 : Fin d → ℤ) j₀ 1 := by simp
      rw [hv]
      have hj₀ : discreteHeat1D t 1 ≥ Real.exp (-(1 / (d : ℝ))) * (1 / (2 * (d : ℝ))) := by
        unfold discreteHeat1D
        rw [Int.natAbs_one, h2t]
        have hexp : Real.exp (-2 * t) = Real.exp (-(1 / (d : ℝ))) := by rw [← h2t]; ring_nf
        rw [hexp]
        have hlead := lead_term_le_besselI 1 (by positivity : 0 ≤ 1 / (d : ℝ))
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hlead
        have h12 : (1 / (d : ℝ)) / 2 = 1 / (2 * (d : ℝ)) := by ring
        rw [h12] at hlead
        exact mul_le_mul_of_nonneg_left hlead (Real.exp_pos _).le
      have h0 : discreteHeat1D t 0 ≥ Real.exp (-(1 / (d : ℝ))) := by
        unfold discreteHeat1D
        rw [Int.natAbs_zero, h2t]
        have hexp : Real.exp (-2 * t) = Real.exp (-(1 / (d : ℝ))) := by rw [← h2t]; ring_nf
        rw [hexp]
        exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_besselI_zero (by positivity))
      unfold discreteHeatKernel
      calc 1 / (2 * Real.exp 1 * (d : ℝ))
          = ∏ j : Fin d,
              (Real.exp (-(1 / (d : ℝ))) *
                if j = j₀ then 1 / (2 * (d : ℝ)) else 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_nat_mul]
            have hmd : (d : ℝ) * (-(1 / (d : ℝ))) = -1 := by field_simp [hd0.ne']
            rw [hmd, Real.exp_neg]
            simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
            field_simp [(Real.exp_pos 1).ne', hd0.ne']
        _ ≤ ∏ j : Fin d, discreteHeat1D t (Function.update (0 : Fin d → ℤ) j₀ 1 j) := by
            refine finset_prod_le_prod Finset.univ _ _ (fun j _ => ?_) (fun j _ => ?_)
            · by_cases hj : j = j₀ <;> simp only [hj, ↓reduceIte] <;> positivity
            · by_cases hj : j = j₀
              · subst hj; simp only [Function.update_self, ↓reduceIte]; exact hj₀
              · simp only [Function.update_of_ne hj, Pi.zero_apply, hj, ↓reduceIte, mul_one]
                exact h0
    · -- Case `z = -e_{j₀}` (`|-1| = 1`).
      have hv :
          Function.update (0 : Fin d → ℤ) j₀ ((0 : Fin d → ℤ) j₀ - 1) =
            Function.update (0 : Fin d → ℤ) j₀ (-1) := by simp
      rw [hv]
      have hj₀ : discreteHeat1D t (-1) ≥ Real.exp (-(1 / (d : ℝ))) * (1 / (2 * (d : ℝ))) := by
        unfold discreteHeat1D
        have ha : (-1 : ℤ).natAbs = 1 := rfl
        rw [ha, h2t]
        have hexp : Real.exp (-2 * t) = Real.exp (-(1 / (d : ℝ))) := by rw [← h2t]; ring_nf
        rw [hexp]
        have hlead := lead_term_le_besselI 1 (by positivity : 0 ≤ 1 / (d : ℝ))
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hlead
        have h12 : (1 / (d : ℝ)) / 2 = 1 / (2 * (d : ℝ)) := by ring
        rw [h12] at hlead
        exact mul_le_mul_of_nonneg_left hlead (Real.exp_pos _).le
      have h0 : discreteHeat1D t 0 ≥ Real.exp (-(1 / (d : ℝ))) := by
        unfold discreteHeat1D
        rw [Int.natAbs_zero, h2t]
        have hexp : Real.exp (-2 * t) = Real.exp (-(1 / (d : ℝ))) := by rw [← h2t]; ring_nf
        rw [hexp]
        exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_besselI_zero (by positivity))
      unfold discreteHeatKernel
      calc 1 / (2 * Real.exp 1 * (d : ℝ))
          = ∏ j : Fin d,
              (Real.exp (-(1 / (d : ℝ))) *
                if j = j₀ then 1 / (2 * (d : ℝ)) else 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_nat_mul]
            have hmd : (d : ℝ) * (-(1 / (d : ℝ))) = -1 := by field_simp [hd0.ne']
            rw [hmd, Real.exp_neg]
            simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
            field_simp [(Real.exp_pos 1).ne', hd0.ne']
        _ ≤ ∏ j : Fin d, discreteHeat1D t (Function.update (0 : Fin d → ℤ) j₀ (-1) j) := by
            refine finset_prod_le_prod Finset.univ _ _ (fun j _ => ?_) (fun j _ => ?_)
            · by_cases hj : j = j₀ <;> simp only [hj, ↓reduceIte] <;> positivity
            · by_cases hj : j = j₀
              · subst hj; simp only [Function.update_self, ↓reduceIte]; exact hj₀
              · simp only [Function.update_of_ne hj, Pi.zero_apply, hj, ↓reduceIte, mul_one]
                exact h0
  refine ⟨hk_ge, ?_, ?_⟩
  · rw [card_discreteEuclidBall_one]
    push_cast
    have hlow_pos : 0 < 1 / (2 * Real.exp 1 * (d : ℝ)) := by positivity
    have hd21_ne : 2 * (d : ℝ) + 1 ≠ 0 := by positivity
    calc (1 / (2 * (d : ℝ) + 1)) / discreteHeatKernel d t z
        ≤ (1 / (2 * (d : ℝ) + 1)) / (1 / (2 * Real.exp 1 * (d : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hlow_pos hk_ge
      _ = (2 * Real.exp 1 * (d : ℝ)) / (2 * (d : ℝ) + 1) := by
          field_simp [(Real.exp_pos 1).ne', hd0.ne', hd21_ne]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.exp_pos 1]

/-- Mesoscopic hypercube corner `(1, …, 1) ∈ B_d^d` and exact `d`-fold Bessel factorization
`p_t^{ℤ^d}(1, …, 1) = q_t(1)^d`. -/
theorem hypercube_corner_mem_and_heat_factorization (d : ℕ) (t : ℝ) :
    (fun _ : Fin d => (1 : ℤ)) ∈ discreteEuclidBall d d ∧
      discreteHeatKernel d t (fun _ : Fin d => (1 : ℤ)) = (discreteHeat1D t 1) ^ d := by
  refine ⟨?_, ?_⟩
  · rw [mem_discreteEuclidBall_iff]
    simp
  · unfold discreteHeatKernel
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Macroscopic Bessel-Ratio Log-Sum Inequality:**
For all `u ≥ 0` and `v ≥ 0`, `1 + u + u² / 2 + v ≤ exp(u + v)`. -/
theorem one_add_quad_add_le_exp {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    1 + u + u ^ 2 / 2 + v ≤ Real.exp (u + v) := by
  have huv_nn : 0 ≤ u + v := add_nonneg hu hv
  have hsum := Real.sum_le_exp_of_nonneg huv_nn 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have hsq : u ^ 2 / 2 ≤ (u + v) ^ 2 / 2 := by nlinarith
  linarith

/-- Telescopic Bessel-ratio product bound:
for all `τ > 0` and `m : ℕ`,
`∏_{j=0}^{m-1} (1 + (j + 1/2)/τ + ((j + 1/2)/τ)² / 2 + (j + 1)/τ²) ≤ exp(m² / (2τ) + m² / τ²)`. -/
theorem macroscopic_bessel_ratio_prod_le_exp {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    (∏ j ∈ Finset.range m,
        (1 + ((j : ℝ) + 1 / 2) / τ + (((j : ℝ) + 1 / 2) / τ) ^ 2 / 2 +
          ((j : ℝ) + 1) / τ ^ 2)) ≤
      Real.exp ((m : ℝ) ^ 2 / (2 * τ) + (m : ℝ) ^ 2 / τ ^ 2) := by
  have hprod_le :
      (∏ j ∈ Finset.range m,
          (1 + ((j : ℝ) + 1 / 2) / τ + (((j : ℝ) + 1 / 2) / τ) ^ 2 / 2 +
            ((j : ℝ) + 1) / τ ^ 2)) ≤
        ∏ j ∈ Finset.range m,
          Real.exp (((j : ℝ) + 1 / 2) / τ + ((j : ℝ) + 1) / τ ^ 2) := by
    refine finset_prod_le_prod (Finset.range m) _ _ (fun j _ => by positivity) (fun j _ => ?_)
    exact one_add_quad_add_le_exp (by positivity) (by positivity)
  rw [← Real.exp_sum] at hprod_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hsum_eval : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, (((j : ℝ) + 1 / 2) / τ + ((j : ℝ) + 1) / τ ^ 2)) =
        (k : ℝ) ^ 2 / (2 * τ) + ((k : ℝ) * ((k : ℝ) + 1)) / (2 * τ ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp [hτ.ne']
      ring
  rw [hsum_eval m]
  cases m with
  | zero => simp
  | succ n =>
    have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hnum : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have hdiv :
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) / (2 * τ ^ 2) ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 / τ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hτ]
    linarith

/-! ### 3.2. Discrete Heat Maximal Operator & Conditional Weak-`(1, 1)` Synthesis -/

/-- Continuous-time discrete heat propagator `(e^{t Δ_{ℤ^d}} f)(x) = ∑' y, p_t^{ℤ^d}(x - y) f(y)`. -/
noncomputable def discreteHeatSemigroup (d : ℕ) (t : ℝ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ℝ :=
  ∑' y : (Fin d → ℤ), discreteHeatKernel d t (x - y) * f y

/-- Continuous-time discrete heat maximal operator `ℋ_*^{ℤ^d} f(x) = ⨆_{t > 0} ‖e^{t Δ_{ℤ^d}} f(x)‖ₑ`. -/
noncomputable def discreteHeatMaximal (d : ℕ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ENNReal :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ‖discreteHeatSemigroup d t f x‖ₑ

/-- Full-radius discrete Euclidean ball maximal operator
`ℳ_*^d f(x) = ⨆_{k : ℕ} ℳ_{√k, ℤ^d} f(x)`. -/
noncomputable def discreteEuclidBallMaximal (d : ℕ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ENNReal :=
  ⨆ k : ℕ, ENNReal.ofReal (discreteEuclidBallAvg d k f x)

/-- Dyadic discrete Euclidean ball maximal operator
`ℳ_{dyad}^d f(x) = ⨆_{m : ℕ} ℳ_{2^m, ℤ^d} f(x)`. -/
noncomputable def dyadicDiscreteEuclidBallMaximal (d : ℕ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ENNReal :=
  ⨆ m : ℕ, ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x)

/-- Explicit `def ... : Prop` hypothesis for the discrete heat maximal `O(log(1 + d))` bound:
logarithmic weak-type `(1, 1)` bound `‖ℋ_*^{ℤ^d} f‖_{ℓ^{1,∞}(ℤ^d)} ≤ C_heat log(1 + d) ‖f‖_{ℓ¹(ℤ^d)}`
across all `d ≥ 1` and `f ∈ ℓ¹(ℤ^d)`. -/
def DiscreteHeatMaximalLogBound (C_heat : ℝ) : Prop :=
  0 < C_heat ∧ ∀ (d : ℕ), 1 ≤ d →
    ∀ (f : (Fin d → ℤ) → ℝ), Summable (fun x => ‖f x‖) →
      HasWeakOneOneBound Measure.count (discreteHeatMaximal d f)
        (∑' x : (Fin d → ℤ), ‖f x‖ₑ) (C_heat * Real.log (1 + (d : ℝ)))

/-- Explicit `def ... : Prop` hypothesis for macroscopic Bessel heat domination at macroscopic radii `k > d³`
(bypassing minor-arc theta bounds):
for every `d ≥ 1` and `k > d³`, there exists `t > 0` (specifically `t = k / (2d)`) such that
`1 / |B_k^d| ≤ C_dom √d p_t^{ℤ^d}(z)` for all `z ∈ B_k^d`. -/
def MacroscopicDiscreteBallHeatDomination (C_dom : ℝ) : Prop :=
  0 < C_dom ∧ ∀ (d k : ℕ), 1 ≤ d → d ^ 3 < k →
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ discreteEuclidBall d k,
      1 / ((discreteEuclidBall d k).card : ℝ) ≤
        C_dom * Real.sqrt (d : ℝ) * discreteHeatKernel d t z

/-- Explicit `def ... : Prop` hypothesis for the macroscopic Bessel heat-kernel lower bound
(at `k > d³` where `exp(-d² / k) ≥ exp(-1 / d) ≥ e^{-1}`):
`p_{k/(2d)}^{ℤ^d}(z) ≥ c_bessel (d / (2 π e k))^{d / 2}` for all `d ≥ 1`, `k > d³`, `z ∈ B_k^d`. -/
def MacroscopicBesselHeatLowerBound (c_bessel : ℝ) : Prop :=
  0 < c_bessel ∧ ∀ (d k : ℕ), 1 ≤ d → d ^ 3 < k → ∀ z ∈ discreteEuclidBall d k,
    c_bessel * ((d : ℝ) / (2 * π * Real.exp 1 * (k : ℝ))) ^ ((d : ℝ) / 2) ≤
      discreteHeatKernel d ((k : ℝ) / (2 * (d : ℝ))) z

/-- Unconditional derivation of `MacroscopicDiscreteBallHeatDomination` from the macroscopic Bessel heat lower bound combined with
our unconditionally proved macroscopic volume lower bound (`macroscopic_card_discreteEuclidBall_ge`),
with explicit constant `C_dom = 3 e / c_bessel`. -/
theorem macroscopicBesselHeatLowerBound_implies_domination {c_bessel : ℝ}
    (hBessel : MacroscopicBesselHeatLowerBound c_bessel) :
    MacroscopicDiscreteBallHeatDomination (3 * Real.exp 1 / c_bessel) := by
  have hc : 0 < c_bessel := hBessel.1
  refine ⟨by positivity, fun d k hd hk => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < k := by
    have : 0 < k := lt_of_lt_of_le (pow_pos hd 3) hk.le
    exact_mod_cast this
  refine ⟨(k : ℝ) / (2 * (d : ℝ)), by positivity, fun z hz => ?_⟩
  have hcard := (macroscopic_card_discreteEuclidBall_ge hd hk.le).2
  have hp := hBessel.2 d k hd hk z hz
  have hrpow_cancel :
      (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2) *
        ((d : ℝ) / (2 * π * Real.exp 1 * (k : ℝ))) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hmul :
        (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) *
          ((d : ℝ) / (2 * π * Real.exp 1 * (k : ℝ))) = 1 := by
      field_simp [hd0.ne', hk_pos.ne', Real.pi_pos.ne', (Real.exp_pos 1).ne']
    rw [hmul, Real.one_rpow]
  have hprod_ge :
      (Real.exp (-1) * c_bessel / (3 * Real.sqrt (d : ℝ))) ≤
        ((discreteEuclidBall d k).card : ℝ) *
          discreteHeatKernel d ((k : ℝ) / (2 * (d : ℝ))) z := by
    calc Real.exp (-1) * c_bessel / (3 * Real.sqrt (d : ℝ))
        = ((Real.exp (-1) / (3 * Real.sqrt (d : ℝ))) *
            (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2)) *
          (c_bessel * ((d : ℝ) / (2 * π * Real.exp 1 * (k : ℝ))) ^ ((d : ℝ) / 2)) := by
          have hrw :
              ((Real.exp (-1) / (3 * Real.sqrt (d : ℝ))) *
                (2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2)) *
              (c_bessel * ((d : ℝ) / (2 * π * Real.exp 1 * (k : ℝ))) ^ ((d : ℝ) / 2)) =
                (Real.exp (-1) * c_bessel / (3 * Real.sqrt (d : ℝ))) *
                  ((2 * π * Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2) *
                    ((d : ℝ) / (2 * π * Real.exp 1 * (k : ℝ))) ^ ((d : ℝ) / 2)) := by ring
          rw [hrw, hrpow_cancel, mul_one]
      _ ≤ ((discreteEuclidBall d k).card : ℝ) *
            discreteHeatKernel d ((k : ℝ) / (2 * (d : ℝ))) z :=
          mul_le_mul hcard hp (by positivity) (by positivity)
  have hc_pos : (0 : ℝ) < (discreteEuclidBall d k).card := by
    exact_mod_cast card_discreteEuclidBall_pos d k
  rw [div_le_iff₀ hc_pos]
  have hmul_scale := mul_le_mul_of_nonneg_left hprod_ge
    (by positivity : 0 ≤ (3 * Real.exp 1 / c_bessel) * Real.sqrt (d : ℝ))
  have hlhs_one :
      (3 * Real.exp 1 / c_bessel) * Real.sqrt (d : ℝ) *
        (Real.exp (-1) * c_bessel / (3 * Real.sqrt (d : ℝ))) = 1 := by
    have hexp_inv : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
    field_simp [hc.ne', hsd_ne]
    nlinarith [hexp_inv]
  linarith

/-- Pointwise operator majorization on macroscopic scales `k > d³`:
for `f ∈ ℓ¹(ℤ^d)`, `ℳ_{√k, ℤ^d} f(x) ≤ C_dom √d ℋ_*^{ℤ^d} |f|(x)`. -/
theorem discreteEuclidBallAvg_le_discreteHeatMaximal_of_macroscopic {C_dom : ℝ}
    (hDom : MacroscopicDiscreteBallHeatDomination C_dom) {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 3 < k)
    {f : (Fin d → ℤ) → ℝ} (hf : Summable (fun y => ‖f y‖)) (x : Fin d → ℤ) :
    ENNReal.ofReal (discreteEuclidBallAvg d k f x) ≤
      ENNReal.ofReal (C_dom * Real.sqrt (d : ℝ)) *
        discreteHeatMaximal d (fun y => |f y|) x := by
  have hC_pos : 0 < C_dom := hDom.1
  obtain ⟨t, ht, hkern⟩ := hDom.2 d k hd hk
  have hf_shift : Summable (fun z : Fin d → ℤ => |f (x - z)|) := by
    have hnorm : Summable (fun y : Fin d → ℤ => |f y|) := by
      simpa [Real.norm_eq_abs] using hf
    exact ((Equiv.subLeft x).summable_iff (f := fun y => |f y|)).mpr hnorm
  have hprod_sum : Summable (fun z : Fin d → ℤ => discreteHeatKernel d t z * |f (x - z)|) :=
    Summable.of_nonneg_of_le
      (fun z => mul_nonneg (discreteHeatKernel_nonneg d ht.le z) (abs_nonneg _))
      (fun z => mul_le_of_le_one_left (abs_nonneg _) (discreteHeatKernel_le_one d ht.le z))
      hf_shift
  have htsum_eq :
      (∑' z : (Fin d → ℤ), discreteHeatKernel d t z * |f (x - z)|) =
        discreteHeatSemigroup d t (fun y => |f y|) x := by
    unfold discreteHeatSemigroup
    have hsub := (Equiv.subLeft x).tsum_eq (fun y => discreteHeatKernel d t (x - y) * |f y|)
    refine (tsum_congr (fun z => ?_)).trans hsub
    change discreteHeatKernel d t z * |f (x - z)| =
      discreteHeatKernel d t (x - (x - z)) * |f (x - z)|
    rw [sub_sub_cancel]
  have hfin_le :
      discreteEuclidBallAvg d k f x ≤
        C_dom * Real.sqrt (d : ℝ) * discreteHeatSemigroup d t (fun y => |f y|) x := by
    unfold discreteEuclidBallAvg
    rw [Finset.mul_sum]
    calc ∑ z ∈ discreteEuclidBall d k,
            (1 / ((discreteEuclidBall d k).card : ℝ)) * |f (x - z)|
        ≤ ∑ z ∈ discreteEuclidBall d k,
            (C_dom * Real.sqrt (d : ℝ) * discreteHeatKernel d t z) * |f (x - z)| :=
          Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_right (hkern z hz) (abs_nonneg _))
      _ = C_dom * Real.sqrt (d : ℝ) *
            ∑ z ∈ discreteEuclidBall d k, discreteHeatKernel d t z * |f (x - z)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ C_dom * Real.sqrt (d : ℝ) *
            ∑' z : (Fin d → ℤ), discreteHeatKernel d t z * |f (x - z)| :=
          mul_le_mul_of_nonneg_left
            (hprod_sum.sum_le_tsum (discreteEuclidBall d k)
              (fun z _ => mul_nonneg (discreteHeatKernel_nonneg d ht.le z) (abs_nonneg _)))
            (by positivity)
      _ = C_dom * Real.sqrt (d : ℝ) * discreteHeatSemigroup d t (fun y => |f y|) x := by
          rw [htsum_eq]
  have hsemi_nn : 0 ≤ discreteHeatSemigroup d t (fun y => |f y|) x :=
    tsum_nonneg (fun y => mul_nonneg (discreteHeatKernel_nonneg d ht.le (x - y)) (abs_nonneg _))
  calc ENNReal.ofReal (discreteEuclidBallAvg d k f x)
      ≤ ENNReal.ofReal (C_dom * Real.sqrt (d : ℝ) *
          discreteHeatSemigroup d t (fun y => |f y|) x) := ENNReal.ofReal_le_ofReal hfin_le
    _ = ENNReal.ofReal (C_dom * Real.sqrt (d : ℝ)) *
          ‖discreteHeatSemigroup d t (fun y => |f y|) x‖ₑ := by
        rw [ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs, abs_of_nonneg hsemi_nn]
    _ ≤ ENNReal.ofReal (C_dom * Real.sqrt (d : ℝ)) *
          discreteHeatMaximal d (fun y => |f y|) x :=
        mul_le_mul' le_rfl (le_iSup₂_of_le t ht le_rfl)

private lemma count_weak_of_tsum {d : ℕ} (G : (Fin d → ℤ) → ENNReal) {lam : ℝ} :
    ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < G x} ≤
      ∑' x : (Fin d → ℤ), G x := by
  let A := {x : Fin d → ℤ | ENNReal.ofReal lam < G x}
  calc ENNReal.ofReal lam * Measure.count A
      = ∫⁻ _ in A, ENNReal.ofReal lam ∂Measure.count := (setLIntegral_const A _).symm
    _ ≤ ∫⁻ x in A, G x ∂Measure.count :=
        setLIntegral_mono' MeasurableSet.of_discrete (fun x hx => hx.le)
    _ ≤ ∫⁻ x, G x ∂Measure.count := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∑' x : (Fin d → ℤ), G x := lintegral_count G

private lemma tsum_eNorm_eq_top_of_not_summable {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf : ¬Summable (fun x => ‖f x‖)) :
    (∑' x : (Fin d → ℤ), ‖f x‖ₑ) = ⊤ := by
  by_contra hne
  apply hf
  have hst := ENNReal.summable_toReal hne
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs] using hst

/-- **Dyadic Discrete Euclidean-Ball Weak-`(1, 1)` Bound:**
Assuming `DiscreteHeatMaximalLogBound C_heat` and
`MacroscopicDiscreteBallHeatDomination C_dom` (on `k > d³`), the dyadic discrete
Euclidean ball maximal operator satisfies the `O(√d log(1 + d))` weak-type `(1, 1)` bound
`HasWeakOneOneBound Measure.count (dyadicDiscreteEuclidBallMaximal d f) (∑' x, ‖f x‖ₑ)
  ((5 + C_dom * C_heat) * √d * log(1 + d))` across all `d ≥ 1` and all `f : ℤ^d → ℝ`. -/
theorem dyadic_discreteEuclidBall_weakOneOne {C_heat C_dom : ℝ}
    (hHeat : DiscreteHeatMaximalLogBound C_heat)
    (hDom : MacroscopicDiscreteBallHeatDomination C_dom)
    {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ) :
    HasWeakOneOneBound Measure.count (dyadicDiscreteEuclidBallMaximal d f)
      (∑' x : (Fin d → ℤ), ‖f x‖ₑ)
      ((5 + C_dom * C_heat) * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) := by
  intro lam hlam
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
  have hlog_pos : 0 < Real.log (1 + (d : ℝ)) := Real.log_pos (by linarith)
  have hC_pos : 0 < (5 + C_dom * C_heat) * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have := hHeat.1; have := hDom.1; positivity
  by_cases hf : Summable (fun x => ‖f x‖)
  · let F₁ : (Fin d → ℤ) → ENNReal := fun x =>
      ⨆ m : ℕ, ⨆ _ : (2 ^ m) ^ 2 ≤ d ^ 3,
        ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x)
    let F₂ : (Fin d → ℤ) → ENNReal := fun x =>
      ⨆ m : ℕ, ⨆ _ : d ^ 3 < (2 ^ m) ^ 2,
        ENNReal.ofReal (discreteEuclidBallAvg d ((2 ^ m) ^ 2) f x)
    have hsplit : ∀ x : (Fin d → ℤ),
        dyadicDiscreteEuclidBallMaximal d f x ≤ F₁ x ⊔ F₂ x := by
      intro x
      unfold dyadicDiscreteEuclidBallMaximal
      refine iSup_le (fun m => ?_)
      by_cases hm : (2 ^ m) ^ 2 ≤ d ^ 3
      · exact le_sup_of_le_left (le_iSup₂_of_le m hm le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le m (not_le.mp hm) le_rfl)
    have hset :
        {x : Fin d → ℤ | ENNReal.ofReal lam < dyadicDiscreteEuclidBallMaximal d f x} ⊆
          {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} ∪
            {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} :=
      fun x hx => lt_sup_iff.mp (lt_of_lt_of_le hx (hsplit x))
    have hsmall :
        ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} ≤
          ENNReal.ofReal (5 * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
            ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
      have hc_le : 5 * Real.log (1 + (d : ℝ)) ≤
          5 * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ)) := by nlinarith
      calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x}
          ≤ ∑' x : (Fin d → ℤ), F₁ x := count_weak_of_tsum F₁
        _ ≤ ENNReal.ofReal (5 * Real.log (1 + (d : ℝ))) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
            tsum_small_dyadic_discreteEuclidBallAvg_le hd f
        _ ≤ ENNReal.ofReal (5 * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hc_le) le_rfl
    have hlarge :
        ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} ≤
          ENNReal.ofReal (C_dom * C_heat * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
            ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
      set K := C_dom * Real.sqrt (d : ℝ)
      have hK_pos : 0 < K := by have := hDom.1; positivity
      have hF₂_dom : ∀ x : (Fin d → ℤ),
          F₂ x ≤ ENNReal.ofReal K * discreteHeatMaximal d (fun y => |f y|) x :=
        fun x => iSup₂_le (fun m hm =>
          discreteEuclidBallAvg_le_discreteHeatMaximal_of_macroscopic hDom hd hm hf x)
      have hsub₂ :
          {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} ⊆
            {x : Fin d → ℤ | ENNReal.ofReal (lam / K) <
              discreteHeatMaximal d (fun y => |f y|) x} := by
        intro x hx
        have hlt := lt_of_lt_of_le hx (hF₂_dom x)
        have hrew : ENNReal.ofReal lam = ENNReal.ofReal K * ENNReal.ofReal (lam / K) := by
          rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']
        rw [hrew] at hlt
        by_contra hle
        exact not_lt_of_ge (mul_le_mul' le_rfl (not_lt.mp hle)) hlt
      have hf_abs : Summable (fun y => ‖|f y|‖) := by simpa using hf
      have hw_heat := hHeat.2 d hd (fun y => |f y|) hf_abs (lam / K) (div_pos hlam hK_pos)
      have hnorm_abs : (∑' y : (Fin d → ℤ), ‖|f y|‖ₑ) = ∑' y : (Fin d → ℤ), ‖f y‖ₑ := by
        refine tsum_congr (fun y => ?_)
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
      rw [hnorm_abs] at hw_heat
      have hrew : ENNReal.ofReal lam = ENNReal.ofReal K * ENNReal.ofReal (lam / K) := by
        rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']
      calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}
          = ENNReal.ofReal K *
              (ENNReal.ofReal (lam / K) *
                Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}) := by
            rw [← mul_assoc, ← hrew]
        _ ≤ ENNReal.ofReal K *
              (ENNReal.ofReal (lam / K) *
                Measure.count {x : Fin d → ℤ | ENNReal.ofReal (lam / K) <
                  discreteHeatMaximal d (fun y => |f y|) x}) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hsub₂))
        _ ≤ ENNReal.ofReal K *
              (ENNReal.ofReal (C_heat * Real.log (1 + (d : ℝ))) *
                ∑' x : (Fin d → ℤ), ‖f x‖ₑ) :=
            mul_le_mul' le_rfl hw_heat
        _ = ENNReal.ofReal (C_dom * C_heat * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hK_pos.le]
            congr 2; simp only [K]; ring
    calc ENNReal.ofReal lam *
          Measure.count {x : Fin d → ℤ |
            ENNReal.ofReal lam < dyadicDiscreteEuclidBallMaximal d f x}
        ≤ ENNReal.ofReal lam *
            (Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} +
              Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}) :=
          mul_le_mul' le_rfl (le_trans (measure_mono hset) (measure_union_le _ _))
      _ = ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} +
            ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (5 * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
              (∑' x : (Fin d → ℤ), ‖f x‖ₑ) +
            ENNReal.ofReal (C_dom * C_heat * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
              (∑' x : (Fin d → ℤ), ‖f x‖ₑ) :=
          add_le_add hsmall hlarge
      _ = ENNReal.ofReal ((5 + C_dom * C_heat) * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
            ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          have := hHeat.1; have := hDom.1
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  · rw [tsum_eNorm_eq_top_of_not_summable hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

/-- **Full-Radius Discrete Euclidean-Ball Weak-`(1, 1)` Bound:**
Assuming `DiscreteHeatMaximalLogBound C_heat` and
`MacroscopicDiscreteBallHeatDomination C_dom` (on `k > d³`, bypassing HNW
minor-arc theta bounds completely by splitting at `k = d³`), the full-radius discrete Euclidean
ball maximal operator satisfies the `O(d log(1 + d))` weak-type `(1, 1)` bound
`HasWeakOneOneBound Measure.count (discreteEuclidBallMaximal d f) (∑' x, ‖f x‖ₑ)
  ((22 + C_dom * C_heat) * d * log(1 + d))` across all `d ≥ 1` and all `f : ℤ^d → ℝ`. -/
theorem full_discreteEuclidBall_weakOneOne {C_heat C_dom : ℝ}
    (hHeat : DiscreteHeatMaximalLogBound C_heat)
    (hDom : MacroscopicDiscreteBallHeatDomination C_dom)
    {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ) :
    HasWeakOneOneBound Measure.count (discreteEuclidBallMaximal d f)
      (∑' x : (Fin d → ℤ), ‖f x‖ₑ)
      ((22 + C_dom * C_heat) * (d : ℝ) * Real.log (1 + (d : ℝ))) := by
  intro lam hlam
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    conv_rhs => rw [← Real.sqrt_sq hd0.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hlog_pos : 0 < Real.log (1 + (d : ℝ)) := Real.log_pos (by linarith)
  have hC_pos : 0 < (22 + C_dom * C_heat) * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have := hHeat.1; have := hDom.1; positivity
  by_cases hf : Summable (fun x => ‖f x‖)
  · let F₁ : (Fin d → ℤ) → ENNReal := fun x =>
      ⨆ k : ℕ, ⨆ _ : k ≤ d ^ 3, ENNReal.ofReal (discreteEuclidBallAvg d k f x)
    let F₂ : (Fin d → ℤ) → ENNReal := fun x =>
      ⨆ k : ℕ, ⨆ _ : d ^ 3 < k, ENNReal.ofReal (discreteEuclidBallAvg d k f x)
    have hsplit : ∀ x : (Fin d → ℤ),
        discreteEuclidBallMaximal d f x ≤ F₁ x ⊔ F₂ x := by
      intro x
      unfold discreteEuclidBallMaximal
      refine iSup_le (fun k => ?_)
      by_cases hk : k ≤ d ^ 3
      · exact le_sup_of_le_left (le_iSup₂_of_le k hk le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le k (not_le.mp hk) le_rfl)
    have hset :
        {x : Fin d → ℤ | ENNReal.ofReal lam < discreteEuclidBallMaximal d f x} ⊆
          {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} ∪
            {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} :=
      fun x hx => lt_sup_iff.mp (lt_of_lt_of_le hx (hsplit x))
    -- Small/medium scales `0 ≤ k ≤ d³`: unconditional `2^m` cardinality-doubling bound!
    have hsmall :
        ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} ≤
          ENNReal.ofReal (22 * (d : ℝ) * Real.log (1 + (d : ℝ))) *
            ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
      have hbc := maxBucketIndex_cube_add_one_le hd
      have h2bc :
          2 * ((maxBucketIndex d (d ^ 3) + 1 : ℕ) : ENNReal) ≤
            ENNReal.ofReal (22 * (d : ℝ) * Real.log (1 + (d : ℝ))) := by
        have hrew :
            2 * ((maxBucketIndex d (d ^ 3) + 1 : ℕ) : ENNReal) =
              ENNReal.ofReal (2 * ((maxBucketIndex d (d ^ 3) + 1 : ℕ) : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        rw [hrew]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x}
          ≤ ∑' x : (Fin d → ℤ), F₁ x := count_weak_of_tsum F₁
        _ ≤ 2 * ((maxBucketIndex d (d ^ 3) + 1 : ℕ) : ENNReal) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
            (tsum_iSup_discreteEuclidBallAvg_le d (d ^ 3) f).2
        _ ≤ ENNReal.ofReal (22 * (d : ℝ) * Real.log (1 + (d : ℝ))) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
            mul_le_mul' h2bc le_rfl
    -- Macroscopic scales `k > d³`: domination by `C_dom √d ℋ_*^{ℤ^d} |f|` (`√d ≤ d`).
    have hlarge :
        ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} ≤
          ENNReal.ofReal (C_dom * C_heat * (d : ℝ) * Real.log (1 + (d : ℝ))) *
            ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
      set K := C_dom * Real.sqrt (d : ℝ)
      have hK_pos : 0 < K := by have := hDom.1; positivity
      have hF₂_dom : ∀ x : (Fin d → ℤ),
          F₂ x ≤ ENNReal.ofReal K * discreteHeatMaximal d (fun y => |f y|) x :=
        fun x => iSup₂_le (fun k hk =>
          discreteEuclidBallAvg_le_discreteHeatMaximal_of_macroscopic hDom hd hk hf x)
      have hsub₂ :
          {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} ⊆
            {x : Fin d → ℤ | ENNReal.ofReal (lam / K) <
              discreteHeatMaximal d (fun y => |f y|) x} := by
        intro x hx
        have hlt := lt_of_lt_of_le hx (hF₂_dom x)
        have hrew : ENNReal.ofReal lam = ENNReal.ofReal K * ENNReal.ofReal (lam / K) := by
          rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']
        rw [hrew] at hlt
        by_contra hle
        exact not_lt_of_ge (mul_le_mul' le_rfl (not_lt.mp hle)) hlt
      have hf_abs : Summable (fun y => ‖|f y|‖) := by simpa using hf
      have hw_heat := hHeat.2 d hd (fun y => |f y|) hf_abs (lam / K) (div_pos hlam hK_pos)
      have hnorm_abs : (∑' y : (Fin d → ℤ), ‖|f y|‖ₑ) = ∑' y : (Fin d → ℤ), ‖f y‖ₑ := by
        refine tsum_congr (fun y => ?_)
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
      rw [hnorm_abs] at hw_heat
      have hrew : ENNReal.ofReal lam = ENNReal.ofReal K * ENNReal.ofReal (lam / K) := by
        rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']
      have hsd_to_d :
          K * (C_heat * Real.log (1 + (d : ℝ))) ≤
            C_dom * C_heat * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
        simp only [K]
        have hCH : 0 < C_dom * C_heat * Real.log (1 + (d : ℝ)) := by
          have := hDom.1; have := hHeat.1; positivity
        nlinarith
      calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}
          = ENNReal.ofReal K *
              (ENNReal.ofReal (lam / K) *
                Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}) := by
            rw [← mul_assoc, ← hrew]
        _ ≤ ENNReal.ofReal K *
              (ENNReal.ofReal (lam / K) *
                Measure.count {x : Fin d → ℤ | ENNReal.ofReal (lam / K) <
                  discreteHeatMaximal d (fun y => |f y|) x}) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hsub₂))
        _ ≤ ENNReal.ofReal K *
              (ENNReal.ofReal (C_heat * Real.log (1 + (d : ℝ))) *
                ∑' x : (Fin d → ℤ), ‖f x‖ₑ) :=
            mul_le_mul' le_rfl hw_heat
        _ = ENNReal.ofReal (K * (C_heat * Real.log (1 + (d : ℝ)))) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hK_pos.le]
        _ ≤ ENNReal.ofReal (C_dom * C_heat * (d : ℝ) * Real.log (1 + (d : ℝ))) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hsd_to_d) le_rfl
    calc ENNReal.ofReal lam *
          Measure.count {x : Fin d → ℤ |
            ENNReal.ofReal lam < discreteEuclidBallMaximal d f x}
        ≤ ENNReal.ofReal lam *
            (Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} +
              Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}) :=
          mul_le_mul' le_rfl (le_trans (measure_mono hset) (measure_union_le _ _))
      _ = ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} +
            ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (22 * (d : ℝ) * Real.log (1 + (d : ℝ))) *
              (∑' x : (Fin d → ℤ), ‖f x‖ₑ) +
            ENNReal.ofReal (C_dom * C_heat * (d : ℝ) * Real.log (1 + (d : ℝ))) *
              (∑' x : (Fin d → ℤ), ‖f x‖ₑ) :=
          add_le_add hsmall hlarge
      _ = ENNReal.ofReal ((22 + C_dom * C_heat) * (d : ℝ) * Real.log (1 + (d : ℝ))) *
            ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          have := hHeat.1; have := hDom.1
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  · rw [tsum_eNorm_eq_top_of_not_summable hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

end DiscreteLatticeBounds
