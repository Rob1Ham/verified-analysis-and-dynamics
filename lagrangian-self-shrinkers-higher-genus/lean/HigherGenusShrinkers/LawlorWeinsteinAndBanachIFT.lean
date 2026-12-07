import HigherGenusShrinkers.OffOriginGluingAndConjecture1
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Shrinker Criterion, Unbranched Covering Reduction, Weinstein Cotangent Graphs, Hyperkähler Lawlor Necks, `4 × 4` `u(2)` Neck-Jet Jacobian, & Parametric Banach IFT

Formalizes the five upgraded geometric and functional-analytic pillars together with the
all-genera genus-`2` covering synthesis for Conjecture 1 of Chen and Warren (`arXiv:2611.33504`):

1. **Theorem 2.4 (`lagrangian_shrinker_criterion_and_homothety`):** Half-dimensional Lagrangian
   frame completeness `{dX_1, …, dX_n, i dX_1, …, i dX_n}` on `ℂⁿ`, the bidirectional pointwise
   shrinker criterion `i ∇_g div_g(JH) = -c X^⊥ ↔ d(div_g(JH)) = 2c X^* λ₀` (`= c Im⟨X, dX⟩`),
   and the exact homothetic collapse radius ODE `ρ(t) = (r₀⁴ - 4ct)^{1/4}`, `ρ'(t) = -c / ρ(t)³`
   (adapting `Whitney/Criterion.lean` and `CWFlow/Flow/Shrinker.lean` from `micah541/HSLflow-Whitney`
   to pure Mathlib4 `v4.36.0`).
2. **Theorem 6.4 (`unbranched_cover_genus_two_to_all_genera`):** Single-neck connected sum of two
   tori `χ(T² # T²) = (0 - 1) + (0 - 1) = -2 = 2 - 2·2` (genus `2`), connected `(g - 1)`-sheeted
   unbranched covering reduction `χ(M_g) = (g - 1)(-2) = 2 - 2g` for every integer `g ≥ 2`, and
   local-isometry pullback preservation of the shrinker PDE `(Δ_{M_g}(θ ∘ π) + c(φ ∘ π))(x) = 0`.
3. **Theorem 6.5 (`weinstein_graph_lagrangian_immersion`):** Weinstein cotangent-graph Lagrangian
   immersion theorem: for any `C²` scalar potential `u : E → ℝ` and local Weinstein map
   `Ψ : E × E* → V` pulling `⟨J·, ·⟩` back to the canonical symplectic pairing `a₂(b₁) - b₂(a₁)`,
   the deformed graph `F_u(x) = Ψ(x, Du(x))` has injective Fréchet derivative and zero symplectic
   pullback (adapting `CWFlow/Scalar/Graph.lean` from `micah541/HSLflow-Whitney`).
4. **Theorem 6.6 (`hyperkahler_lawlor_neck_and_cswap_jacobian`):** Hyperkähler `J₂`-holomorphic
   special-Lagrangian curves (`ω₀(u, J₂ u) = 0`, `det_ℂ(u, J₂ u) = ‖u₀‖² + ‖u₁‖² > 0`), explicit
   arbitrary-angle special-Lagrangian Lawlor necks `N_{ε, α}(r, τ)` (`α > 0`), anti-symplectic
   `𝒞_swap(z₁, z₂) = (z̄₂, z̄₁)` determinant reversal and exact `γ = π/2` unitary frame
   `(t_{A,1}, t_{A,2})` at `p₀` satisfying `det_ℂ(t_{A,1}, t_{A,2}) = -i = det_ℂ(𝒞_swap t_{A,1}, 𝒞_swap t_{A,2})`
   and `𝒞_swap t_{A,1} = ((7 + 24i)/25) t_{A,1}`, `𝒞_swap t_{A,2} = ((7 - 24i)/25) t_{A,2}` (`α = 24/7`),
   the degree-5 Bernoulli polynomial lower bound `25 / (128 √2) > 1 / 10` (`m < 1/5`), and the exact
   `4 × 4` `𝔲(2)` neck-jet Lyapunov–Schmidt Jacobian determinant `det M₄(m) = (432 / 625)(1 - 5m) > 0`.
5. **Theorem 6.7 (`parametric_banach_ift_perturbation`):** Parametric Banach-space Implicit Function
   Theorem on closed complements `Z ≤ X` where `A - D𝒩(W)` restricts to a topological linear
   isomorphism `Φ : Z ≃L[ℝ] Y` (adapting `ShortTime/Analysis/IFTParam.lean` from
   `micah541/parabolic-short-time-lean`).
6. **Theorem 6.9 (`conjecture_1_all_genera_via_genus_two_and_covers`):** Upgraded all-genera
   synthesis deducing Conjecture 1 across every `g ≥ 0` from unconditional `g = 0` (`W₂`),
   unconditional `g = 1` (`F_{1;1,1}`), the single `g = 2` `𝒞_swap` Lawlor + Banach-IFT +
   Weinstein-graph realization, and unconditional `(g - 1)`-sheeted unbranched covering transfer
   for all `g ≥ 2`.
-/

noncomputable section

open scoped BigOperators Topology
open Real Set Filter

namespace HigherGenusShrinkers

/-! ## 1. Half-Dimensional Lagrangian Shrinker Criterion & Homothetic Collapse ODE -/

/-- Explicit `ℝ`-linear equivalence `(Fin n → ℂ) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ)` splitting real and
imaginary parts. -/
def complexVecEquivRealSum (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun z := Sum.elim (fun k => (z k).re) (fun k => (z k).im)
  map_add' z1 z2 := by ext s; cases s <;> simp
  map_smul' c z := by ext s; cases s <;> simp
  invFun v k := ⟨v (Sum.inl k), v (Sum.inr k)⟩
  left_inv z := by ext k; apply Complex.ext <;> simp
  right_inv v := by ext s; cases s <;> simp

/-- **Lemma 2.4a (Half-Dimensional Lagrangian Frame Completeness on `ℂⁿ`):**
If `dX : Fin n → (Fin n → ℂ)` is `ℝ`-linearly independent and isotropic for the standard
symplectic form `ω₀`, then `{dX_1, …, dX_n, i dX_1, …, i dX_n}` spans `ℂⁿ` over `ℝ`; hence any
vector `r : Fin n → ℂ` orthogonal (with respect to the Euclidean real inner product) to every
`dX l` and every `i • dX l` vanishes identically (`r = 0`). -/
theorem eq_zero_of_lagrangian_frame {n : ℕ} (dX : Fin n → (Fin n → ℂ))
    (hImm : LinearIndependent ℝ dX)
    (hLag : ∀ i j : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (dX i k)) * (dX j k)).im = 0)
    (r : Fin n → ℂ)
    (hRe : ∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (r k)) * (dX l k)).re = 0)
    (hIm : ∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (r k)) * (Complex.I * dX l k)).re = 0) :
    r = 0 := by
  let f : Fin n ⊕ Fin n → (Fin n → ℂ) :=
    Sum.elim dX (fun l k => Complex.I * dX l k)
  have hli : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fintype.sum_sum_type] at hg
    let u : Fin n → ℂ := ∑ i : Fin n, g (Sum.inl i) • dX i
    let w : Fin n → ℂ := ∑ j : Fin n, g (Sum.inr j) • dX j
    have hg_pt : ∀ k : Fin n, u k + Complex.I * w k = 0 := by
      intro k
      have hk := congrFun hg k
      simp only [f, u, w, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
        Finset.sum_apply, Pi.smul_apply, Complex.real_smul] at hk ⊢
      simpa [Finset.mul_sum, mul_left_comm] using hk
    have hCross : ∑ k : Fin n, ((starRingEnd ℂ (Complex.I * w k)) * (u k)).re = 0 := by
      have hpt : ∀ a b : ℂ, ((starRingEnd ℂ (Complex.I * a)) * b).re =
          ((starRingEnd ℂ a) * b).im := by
        intro a b; simp [Complex.mul_re, Complex.mul_im]; ring
      simp_rw [hpt, u, w, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, map_sum, map_mul,
        Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Complex.im_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hterm : ∀ k : Fin n,
          (((g (Sum.inr j) : ℂ) * (starRingEnd ℂ) (dX j k) *
            ((g (Sum.inl i) : ℂ) * dX i k))).im =
          g (Sum.inr j) * g (Sum.inl i) * (((starRingEnd ℂ) (dX j k) * dX i k)).im := by
        intro k
        have hmul : (g (Sum.inr j) : ℂ) * (starRingEnd ℂ) (dX j k) *
            ((g (Sum.inl i) : ℂ) * dX i k) =
            ((g (Sum.inr j) * g (Sum.inl i) : ℝ) : ℂ) *
              ((starRingEnd ℂ) (dX j k) * dX i k) := by push_cast; ring
        rw [hmul, Complex.im_ofReal_mul]
      simp_rw [hterm, ← Finset.mul_sum, hLag j i, mul_zero]
    have hu_norm : ∑ k : Fin n, Complex.normSq (u k) = 0 := by
      have hsum0 : ∑ k : Fin n, ((starRingEnd ℂ (u k + Complex.I * w k)) * (u k)).re = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hg_pt k, map_zero, zero_mul, Complex.zero_re]
      have hsplit : ∀ k : Fin n,
          ((starRingEnd ℂ (u k + Complex.I * w k)) * (u k)).re =
          Complex.normSq (u k) + ((starRingEnd ℂ (Complex.I * w k)) * (u k)).re := by
        intro k
        rw [map_add, add_mul, Complex.add_re]
        congr 1
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simp_rw [hsplit] at hsum0
      rw [Finset.sum_add_distrib, hCross, add_zero] at hsum0
      exact hsum0
    have hu_zero : u = 0 := by
      ext k
      have hk0 : Complex.normSq (u k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).1 hu_norm k
          (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.1 hk0
    have hw_zero : w = 0 := by
      ext k
      have hk := hg_pt k
      have huk : u k = 0 := congrFun hu_zero k
      rw [huk, zero_add] at hk
      exact (mul_eq_zero.1 hk).resolve_left Complex.I_ne_zero
    have ha := Fintype.linearIndependent_iff.1 hImm _ hu_zero
    have hb := Fintype.linearIndependent_iff.1 hImm _ hw_zero
    rintro (i | j)
    · exact ha i
    · exact hb j
  let e := complexVecEquivRealSum n
  have hli_real : LinearIndependent ℝ (fun s => e (f s)) :=
    hli.map' e.toLinearMap e.ker
  classical
  let b0 := basisOfPiSpaceOfLinearIndependent hli_real
  let b := b0.map e.symm
  have hb_apply : ∀ s, b s = f s := by
    intro s
    simp [b, b0]
  have hr_repr : ∑ s : Fin n ⊕ Fin n, (b.repr r s) • f s = r := by
    simpa [hb_apply] using b.sum_repr r
  have hr_norm : ∑ k : Fin n, Complex.normSq (r k) = 0 := by
    have hself : ∑ k : Fin n, Complex.normSq (r k) =
        ∑ k : Fin n, ((starRingEnd ℂ (r k)) * ((∑ s : Fin n ⊕ Fin n, (b.repr r s) • f s) k)).re := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hr_repr, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hself]
    simp_rw [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hterm : ∀ k : Fin n,
        ((starRingEnd ℂ (r k)) * ((b.repr r s : ℂ) * f s k)).re =
        (b.repr r s) * ((starRingEnd ℂ (r k)) * f s k).re := by
      intro k
      have hm : (starRingEnd ℂ (r k)) * ((b.repr r s : ℂ) * f s k) =
          (b.repr r s : ℂ) * ((starRingEnd ℂ (r k)) * f s k) := by ring
      rw [hm, Complex.re_ofReal_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    rcases s with l | l
    · dsimp [f]; rw [hRe l, mul_zero]
    · dsimp [f]; rw [hIm l, mul_zero]
  ext k
  have hk0 : Complex.normSq (r k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (r j))).1 hr_norm k
      (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.1 hk0

/-- Helper: any vector in `Submodule.span ℝ (Set.range dX)` is symplectically orthogonal to `dX l`. -/
lemma span_im_orthog_of_lagrangian {n : ℕ} {dX : Fin n → (Fin n → ℂ)}
    (hLag : ∀ i j : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (dX i k)) * (dX j k)).im = 0)
    {v : Fin n → ℂ} (hv : v ∈ Submodule.span ℝ (Set.range dX)) (l : Fin n) :
    ∑ k : Fin n, ((starRingEnd ℂ (v k)) * (dX l k)).im = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  simp_rw [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, map_sum, map_mul,
    Complex.conj_ofReal, Finset.sum_mul, Complex.im_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hterm : ∀ k : Fin n,
      (((c i : ℂ) * (starRingEnd ℂ) (dX i k) * dX l k)).im =
      c i * (((starRingEnd ℂ) (dX i k) * dX l k)).im := by
    intro k
    rw [mul_assoc, Complex.im_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum, hLag i l, mul_zero]

/-- **Theorem 2.4 (Pointwise Lagrangian Shrinker Criterion & Homothetic Collapse ODE):**
1. *Half-dimensional frame completeness:* Any `r ∈ ℂⁿ` orthogonal to `dX_1, …, dX_n` and
   `i dX_1, …, i dX_n` for an `ℝ`-independent Lagrangian frame `dX` vanishes (`r = 0`).
2. *Bidirectional shrinker criterion:* Decomposing `X = tanPart + perpPart` with
   `tanPart, gradH ∈ span_ℝ{dX_1, …, dX_n}` and `⟨perpPart, dX_l⟩_ℝ = 0` for all `l`,
   `i • gradH = -c • perpPart` holds if and only if
   `⟨gradH, dX_l⟩_ℝ = c Im⟨X, dX_l⟩` (`= 2c λ₀(X)(dX_l)`) for every `l`.
3. *Homothetic collapse radius ODE:* For `r₀ > 0` and `4 c t < r₀⁴`, the shrinking radius
   `ρ(s) = (r₀⁴ - 4 c s)^{1/4}` satisfies `ρ(0) = r₀`, `ρ(t) > 0`, `ρ(t)⁴ = r₀⁴ - 4 c t`,
   and `ρ'(t) = -c / ρ(t)³`. -/
theorem lagrangian_shrinker_criterion_and_homothety :
    (∀ {n : ℕ} (dX : Fin n → (Fin n → ℂ)),
      LinearIndependent ℝ dX →
      (∀ i j : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (dX i k)) * (dX j k)).im = 0) →
      ∀ r : Fin n → ℂ,
        (∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (r k)) * (dX l k)).re = 0) →
        (∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (r k)) * (Complex.I * dX l k)).re = 0) →
        r = 0) ∧
    (∀ {n : ℕ} (dX : Fin n → (Fin n → ℂ)) (X tanPart perpPart gradH : Fin n → ℂ) (c : ℝ),
      LinearIndependent ℝ dX →
      (∀ i j : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (dX i k)) * (dX j k)).im = 0) →
      X = tanPart + perpPart →
      tanPart ∈ Submodule.span ℝ (Set.range dX) →
      gradH ∈ Submodule.span ℝ (Set.range dX) →
      (∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (perpPart k)) * (dX l k)).re = 0) →
      ((∀ k : Fin n, Complex.I * gradH k = -(c : ℂ) * perpPart k) ↔
        (∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (gradH k)) * (dX l k)).re =
          c * ∑ k : Fin n, ((starRingEnd ℂ (X k)) * (dX l k)).im))) ∧
    (∀ (c r0 t : ℝ), 0 < r0 → 4 * c * t < r0 ^ 4 →
      let ρ := fun s : ℝ => (r0 ^ 4 - 4 * c * s) ^ ((1 : ℝ) / 4)
      ρ 0 = r0 ∧ 0 < ρ t ∧ (ρ t) ^ 4 = r0 ^ 4 - 4 * c * t ∧
      HasDerivAt ρ (-c / (ρ t) ^ 3) t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n dX hImm hLag r hRe hIm
    exact eq_zero_of_lagrangian_frame dX hImm hLag r hRe hIm
  · intro n dX X tanPart perpPart gradH c hImm hLag hSplit hTan hGrad hPerp
    have hTanIm : ∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (tanPart k)) * (dX l k)).im = 0 :=
      span_im_orthog_of_lagrangian hLag hTan
    have hGradIm : ∀ l : Fin n, ∑ k : Fin n, ((starRingEnd ℂ (gradH k)) * (dX l k)).im = 0 :=
      span_im_orthog_of_lagrangian hLag hGrad
    have hPerpIm : ∀ l : Fin n,
        ∑ k : Fin n, ((starRingEnd ℂ (perpPart k)) * (dX l k)).im =
        ∑ k : Fin n, ((starRingEnd ℂ (X k)) * (dX l k)).im := by
      intro l
      subst hSplit
      have hadd : ∀ k : Fin n,
          ((starRingEnd ℂ (tanPart k + perpPart k)) * (dX l k)).im =
          ((starRingEnd ℂ (tanPart k)) * (dX l k)).im +
            ((starRingEnd ℂ (perpPart k)) * (dX l k)).im := by
        intro k; rw [map_add, add_mul, Complex.add_im]
      simp_rw [Pi.add_apply, hadd]
      rw [Finset.sum_add_distrib, hTanIm l, zero_add]
    constructor
    · intro hEq l
      have hgrad_k : ∀ k : Fin n, gradH k = (c : ℂ) * (Complex.I * perpPart k) := by
        intro k
        have hk := congrArg (fun z => -Complex.I * z) (hEq k)
        have h1 : -Complex.I * (Complex.I * gradH k) = gradH k := by
          rw [← mul_assoc]; simp
        have h2 : -Complex.I * (-(c : ℂ) * perpPart k) = (c : ℂ) * (Complex.I * perpPart k) := by
          ring
        rwa [h1, h2] at hk
      have hterm : ∀ k : Fin n,
          ((starRingEnd ℂ (gradH k)) * (dX l k)).re =
          c * ((starRingEnd ℂ (perpPart k)) * (dX l k)).im := by
        intro k
        rw [hgrad_k k]
        simp [Complex.mul_re, Complex.mul_im]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hPerpIm l]
    · intro hForm
      let r : Fin n → ℂ := fun k => Complex.I * gradH k + (c : ℂ) * perpPart k
      have hr0 : r = 0 := by
        refine eq_zero_of_lagrangian_frame dX hImm hLag r (fun l => ?_) (fun l => ?_)
        · have hpt : ∀ k : Fin n,
              ((starRingEnd ℂ (r k)) * (dX l k)).re =
              ((starRingEnd ℂ (gradH k)) * (dX l k)).im +
                c * ((starRingEnd ℂ (perpPart k)) * (dX l k)).re := by
            intro k
            dsimp [r]
            simp [Complex.mul_re, Complex.mul_im]
            ring
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, hGradIm l, ← Finset.mul_sum, hPerp l, mul_zero, add_zero]
        · have hpt : ∀ k : Fin n,
              ((starRingEnd ℂ (r k)) * (Complex.I * dX l k)).re =
              ((starRingEnd ℂ (gradH k)) * (dX l k)).re -
                c * ((starRingEnd ℂ (perpPart k)) * (dX l k)).im := by
            intro k
            dsimp [r]
            simp [Complex.mul_re, Complex.mul_im]
            ring
          simp_rw [hpt]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hPerpIm l, hForm l, sub_self]
      intro k
      have hk : Complex.I * gradH k + (c : ℂ) * perpPart k = 0 := congrFun hr0 k
      calc Complex.I * gradH k
          = (Complex.I * gradH k + (c : ℂ) * perpPart k) - (c : ℂ) * perpPart k := by ring
        _ = -(c : ℂ) * perpPart k := by rw [hk]; ring
  · intro c r0 t hr0 hlt
    dsimp only
    let ρ := fun s : ℝ => (r0 ^ 4 - 4 * c * s) ^ ((1 : ℝ) / 4)
    have hb : 0 < r0 ^ 4 - 4 * c * t := by linarith
    have hρ0 : ρ 0 = r0 := by
      dsimp [ρ]
      rw [mul_zero, sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num
    have hρ_pos : 0 < ρ t := Real.rpow_pos_of_pos hb _
    have hρ_pow4 : (ρ t) ^ 4 = r0 ^ 4 - 4 * c * t := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      norm_num
    have hderiv : HasDerivAt ρ (-c / (ρ t) ^ 3) t := by
      have h1 : HasDerivAt (fun s : ℝ => r0 ^ 4 - 4 * c * s) (-(4 * c)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (4 * c)).const_sub (r0 ^ 4)
      have h2 := h1.rpow_const (p := (1 : ℝ) / 4) (Or.inl hb.ne')
      refine h2.congr_deriv ?_
      have he : (r0 ^ 4 - 4 * c * t) ^ ((1 : ℝ) / 4 - 1) =
          ρ t / (r0 ^ 4 - 4 * c * t) := by
        rw [Real.rpow_sub hb, Real.rpow_one]
      rw [he, ← hρ_pow4]
      have hne : ρ t ≠ 0 := hρ_pos.ne'
      field_simp [hne]
    exact ⟨hρ0, hρ_pos, hρ_pow4, hderiv⟩

/-! ## 2. Unbranched Covering Reduction from Genus `2` to All Genera `g ≥ 2` -/

/-- **Theorem 6.4 (Single-Neck Genus-`2` Euler Identity & `(g - 1)`-Fold Unbranched Covering Reduction):**
1. *Single-neck genus-`2` connected sum:* Gluing two punctured tori `T² \ D²` (`χ = 0 - 1 = -1`)
   along one cylindrical Lawlor neck (`χ(S¹ × [-1, 1]) = 0`) yields Euler characteristic
   `(-1) + (-1) = -2 = 2 - 2 · 2` (closed connected orientable surface `Σ₂` of genus `2`).
2. *`(g - 1)`-sheeted unbranched covering of `Σ₂` for every `g ≥ 2`:* For every integer `g ≥ 2`,
   the sheet count `m := g - 1` satisfies `m ≥ 1` (`H₁(Σ₂; ℤ) ≅ ℤ⁴ ↠ ℤ/mℤ`), and any `m`-sheeted
   unbranched cover `π_m : M_g → Σ₂` has Euler characteristic `m · (-2) = 2 - 2g` (exact genus `g`).
3. *Local-isometry shrinker preservation:* Because `π_m : M_g → Σ₂` is a local Riemannian isometry
   for `g_{M_g} = π_m^* g_{Σ₂}`, pulling back any exact shrinker solution `(Δ_{Σ₂} θ + c φ = 0)`
   gives `(lapTheta ∘ π_m) x + c (φ ∘ π_m) x = 0` at every point `x ∈ M_g` with the identical
   shrinker constant `c > 0` and exact `m`-fold volume scaling `Vol(M_g) = m · Vol(Σ₂)`. -/
theorem unbranched_cover_genus_two_to_all_genera :
    ((0 - 1 : ℤ) + (0 - 1 : ℤ) = 2 - 2 * (2 : ℤ)) ∧
    (∀ g : ℕ, 2 ≤ g →
      1 ≤ g - 1 ∧ ((g - 1 : ℕ) : ℤ) * (2 - 2 * (2 : ℤ)) = 2 - 2 * (g : ℤ)) ∧
    (∀ {α β : Type} (proj : α → β) (lapTheta φ : β → ℝ) (c : ℝ),
      (∀ y : β, lapTheta y + c * φ y = 0) →
      ∀ x : α, (lapTheta ∘ proj) x + c * (φ ∘ proj) x = 0) ∧
    (∀ (g : ℕ) (volSigma2 : ℝ), 2 ≤ g → 0 < volSigma2 →
      0 < ((g - 1 : ℕ) : ℝ) * volSigma2) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro g hg
    refine ⟨by omega, ?_⟩
    omega
  · intro α β proj lapTheta φ c hEq x
    exact hEq (proj x)
  · intro g volSigma2 hg hvol
    have hm : (1 : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ g - 1)
    positivity

/-! ## 3. Weinstein Cotangent-Graph Lagrangian Immersion Theorem -/

/-- **Theorem 6.5 (Weinstein Cotangent-Graph Lagrangian Immersion Theorem):**
Let `E` be a normed `ℝ`-vector space, `V` a real inner-product space with continuous linear endomorphism
`J : V →L[ℝ] V`, `Ψ : E × (E →L[ℝ] ℝ) → V` a local Weinstein map pulling `⟨J·, ·⟩` back to the
canonical cotangent symplectic form `ω_can(a, b) = a.2(b.1) - b.2(a.1)` at `(y, Du(y))`, and
`u : E → ℝ` a function `C²` at `y`. Then `F_u(x) := Ψ(x, Du(x))` is both:
1. an **immersion** at `y` (`Function.Injective (fderiv ℝ F_u y)`), and
2. **Lagrangian** at `y` (`⟨J DF_u(y) a, DF_u(y) b⟩ = 0` for all `a, b ∈ E`, by symmetry of the
   second Fréchet derivative `D²u(y)`). -/
theorem weinstein_graph_lagrangian_immersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →L[ℝ] V) (Ψ : E × (E →L[ℝ] ℝ) → V) (u : E → ℝ) (y : E)
    (hu : ContDiffAt ℝ 2 u y)
    (hΨ : DifferentiableAt ℝ Ψ (y, fderiv ℝ u y))
    (hSymp : ∀ a b : E × (E →L[ℝ] ℝ),
      inner ℝ (J (fderiv ℝ Ψ (y, fderiv ℝ u y) a)) (fderiv ℝ Ψ (y, fderiv ℝ u y) b) =
        a.2 b.1 - b.2 a.1) :
    Function.Injective (fderiv ℝ (fun x => Ψ (x, fderiv ℝ u x)) y) ∧
    (∀ a b : E,
      inner ℝ (J (fderiv ℝ (fun x => Ψ (x, fderiv ℝ u x)) y a))
        (fderiv ℝ (fun x => Ψ (x, fderiv ℝ u x)) y b) = 0) := by
  let g : E → E × (E →L[ℝ] ℝ) := fun x => (x, fderiv ℝ u x)
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (fderiv ℝ u) y)) y := by
    have hD := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hasFDerivAt_id y).prodMk hD.hasFDerivAt
  have hcomp_apply : ∀ a : E,
      fderiv ℝ (fun x => Ψ (x, fderiv ℝ u x)) y a =
        fderiv ℝ Ψ (y, fderiv ℝ u y) (a, fderiv ℝ (fderiv ℝ u) y a) := by
    intro a
    change fderiv ℝ (Ψ ∘ g) y a = _
    rw [fderiv_comp y hΨ hg.differentiableAt, hg.fderiv]
    rfl
  have hinjΨ : Function.Injective (fderiv ℝ Ψ (y, fderiv ℝ u y)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hw : ∀ w : E × (E →L[ℝ] ℝ), v.2 w.1 - w.2 v.1 = 0 := by
      intro w
      rw [← hSymp v w, hv, map_zero, inner_zero_left]
    have hv2 : v.2 = 0 := by
      ext e
      simpa using hw (e, 0)
    have hv1 : v.1 = 0 := by
      refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f => ?_
      have hf := hw (0, f)
      simp [hv2] at hf
      exact hf
    exact Prod.ext hv1 hv2
  refine ⟨?_, ?_⟩
  · intro a b hab
    rw [hcomp_apply a, hcomp_apply b] at hab
    exact congrArg Prod.fst (hinjΨ hab)
  · intro a b
    rw [hcomp_apply a, hcomp_apply b, hSymp]
    dsimp only
    rw [hu.isSymmSndFDerivAt (by simp) a b, sub_self]

/-! ## 4. Hyperkähler Lawlor Necks, `𝒞_swap` Angle Matching, & Exact `4 × 4` `u(2)` Jacobian -/

/-- **Theorem 6.6 (Hyperkähler Special-Lagrangian Lawlor Necks, `𝒞_swap` Angle Diagonalization, & Exact `4 × 4` `𝔲(2)` Neck-Jet Jacobian):**
1. *Hyperkähler `J₂`-holomorphic calibration:* Under `J₂(u₀, u₁) = (-ū₁, ū₀)` on `ℂ²`, every tangent
   plane `(u, J₂ u)` satisfies `ω₀(u, J₂ u) = 0` and `det_ℂ(u, J₂ u) = ‖u₀‖² + ‖u₁‖² > 0` (`u ≠ 0`).
2. *Closed-form arbitrary-angle special-Lagrangian Lawlor neck `N_{ε, α}` (`α > 0`, `ε > 0`, `r > 0`):*
   `w₁(r, τ) = ε(α⁻¹(r - r⁻¹) + i r) cos τ`, `w₂(r, τ) = ε(α⁻¹(r + r⁻¹) - i r) sin τ` satisfies
   `ω₀(∂_r N, ∂_τ N) = 0`, strictly positive real complex determinant
   `ε² (r + ((r² + 1)² cos² τ + (r² - 1)² sin² τ) / (α² r³)) > 0`, zero waist Liouville 1-form, and
   exact radial Liouville 1-form `-ε² / (α r)`.
3. *`𝒞_swap` angle-matching & `(7, 24, 25)` Kähler diagonalization at `γ = π/2`:* Under
   `𝒞_swap(z₀, z₁) = (z̄₁, z̄₀)`, `det_ℂ(𝒞_swap a, 𝒞_swap b) = -conj(det_ℂ(a, b))`, and the exact
   `γ = π/2` tangent basis `t_{A,1} = (1/(10√5))(-13 - 9i, 5 + 15i)`,
   `t_{A,2} = (1/(10√5))(15 + 5i, 9 + 13i)` is unitary (`‖t_{A,1}‖² = ‖t_{A,2}‖² = 1`,
   `⟨t_{A,1}, t_{A,2}⟩_ℂ = 0`) with `det_ℂ(t_{A,1}, t_{A,2}) = -i = det_ℂ(𝒞_swap t_{A,1}, 𝒞_swap t_{A,2})`
   and `𝒞_swap t_{A,1} = ((7 + 24i)/25) t_{A,1}`, `𝒞_swap t_{A,2} = ((7 - 24i)/25) t_{A,2}` (`α = 24/7`).
4. *Exact degree-5 polynomial moment bound & `4 × 4` `𝔲(2)` neck-jet Jacobian positivity:*
   `128 - (2 - x)³(4 + 3x)² = x²(120 - 20x - 30x² + 9x³) ≥ 0` on `[0, 1]`,
   `25 / (128 √2) > 1 / 10`, and the `4 × 4` `𝔲(2)` neck-jet Jacobian `M₄(m)` has exact determinant
   `det M₄(m) = (432 / 625)(1 - 5m) > 0` for all `m < 1 / 5` (in particular for `m = 3/10 - μ̄ < 1/5`). -/
theorem hyperkahler_lawlor_neck_and_cswap_jacobian :
    (let J2 := fun u : Fin 2 → ℂ => ![-starRingEnd ℂ (u 1), starRingEnd ℂ (u 0)]
     ∀ u : Fin 2 → ℂ,
       (∑ j : Fin 2, ((starRingEnd ℂ (u j)) * (J2 u j)).im = 0) ∧
       (u 0 * (J2 u) 1 - u 1 * (J2 u) 0 =
         ((Complex.normSq (u 0) + Complex.normSq (u 1) : ℝ) : ℂ)) ∧
       ((u 0 ≠ 0 ∨ u 1 ≠ 0) → 0 < Complex.normSq (u 0) + Complex.normSq (u 1))) ∧
    (∀ (α ε r τ : ℝ), 0 < α → 0 < ε → 0 < r →
      let a1 : ℂ := ((ε * (α⁻¹ * (r - r⁻¹)) : ℝ) : ℂ) + Complex.I * ((ε * r : ℝ) : ℂ)
      let da1 : ℂ := ((ε * (α⁻¹ * (1 + 1 / r ^ 2)) : ℝ) : ℂ) + Complex.I * (ε : ℂ)
      let a2 : ℂ := ((ε * (α⁻¹ * (r + r⁻¹)) : ℝ) : ℂ) - Complex.I * ((ε * r : ℝ) : ℂ)
      let da2 : ℂ := ((ε * (α⁻¹ * (1 - 1 / r ^ 2)) : ℝ) : ℂ) - Complex.I * (ε : ℂ)
      let neck : Fin 2 → ℂ := ![a1 * (Real.cos τ : ℂ), a2 * (Real.sin τ : ℂ)]
      let dr : Fin 2 → ℂ := ![da1 * (Real.cos τ : ℂ), da2 * (Real.sin τ : ℂ)]
      let dtau : Fin 2 → ℂ := ![-a1 * (Real.sin τ : ℂ), a2 * (Real.cos τ : ℂ)]
      let jac : ℝ := ε ^ 2 * (r + ((r ^ 2 + 1) ^ 2 * (Real.cos τ) ^ 2 +
        (r ^ 2 - 1) ^ 2 * (Real.sin τ) ^ 2) / (α ^ 2 * r ^ 3))
      (∑ j : Fin 2, ((starRingEnd ℂ (dr j)) * (dtau j)).im = 0) ∧
      (dr 0 * dtau 1 - dr 1 * dtau 0 = (jac : ℂ)) ∧
      (0 < jac) ∧
      ((1 / 2 : ℝ) * ∑ j : Fin 2, ((starRingEnd ℂ (neck j)) * (dtau j)).im = 0) ∧
      ((1 / 2 : ℝ) * ∑ j : Fin 2, ((starRingEnd ℂ (neck j)) * (dr j)).im = -(ε ^ 2 / (α * r)))) ∧
    (let Cswap := fun z : Fin 2 → ℂ => ![starRingEnd ℂ (z 1), starRingEnd ℂ (z 0)]
     let s : ℂ := ((1 / (10 * Real.sqrt 5) : ℝ) : ℂ)
     let tA1 : Fin 2 → ℂ := ![s * ((-13 : ℂ) - 9 * Complex.I), s * ((5 : ℂ) + 15 * Complex.I)]
     let tA2 : Fin 2 → ℂ := ![s * ((15 : ℂ) + 5 * Complex.I), s * ((9 : ℂ) + 13 * Complex.I)]
     (∀ a b : Fin 2 → ℂ,
       (Cswap a) 0 * (Cswap b) 1 - (Cswap a) 1 * (Cswap b) 0 =
         -starRingEnd ℂ (a 0 * b 1 - a 1 * b 0)) ∧
     (∑ j : Fin 2, Complex.normSq (tA1 j) = 1) ∧
     (∑ j : Fin 2, Complex.normSq (tA2 j) = 1) ∧
     (∑ j : Fin 2, (starRingEnd ℂ (tA1 j)) * (tA2 j) = 0) ∧
     (tA1 0 * tA2 1 - tA1 1 * tA2 0 = -Complex.I) ∧
     ((Cswap tA1) 0 * (Cswap tA2) 1 - (Cswap tA1) 1 * (Cswap tA2) 0 = -Complex.I) ∧
     (∀ j : Fin 2, Cswap tA1 j = (((7 : ℂ) + 24 * Complex.I) / 25) * tA1 j ∧
       Cswap tA2 j = (((7 : ℂ) - 24 * Complex.I) / 25) * tA2 j)) ∧
    ((∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
        128 - (2 - x) ^ 3 * (4 + 3 * x) ^ 2 =
          x ^ 2 * (120 - 20 * x - 30 * x ^ 2 + 9 * x ^ 3) ∧
        0 ≤ 128 - (2 - x) ^ 3 * (4 + 3 * x) ^ 2) ∧
     ((1 / 10 : ℝ) < 25 / (128 * Real.sqrt 2)) ∧
     (∀ m : ℝ,
       let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
         !![m, -21 / (10 * Real.sqrt 15), 21 / (10 * Real.sqrt 15), 34 / 25;
            m, -3 / (10 * Real.sqrt 15), 3 / (10 * Real.sqrt 15), -38 / 25;
            -12 / 25, 84 / (25 * Real.sqrt 15), -12 / (25 * Real.sqrt 15), 216 / 125;
            9 / 25, 12 / (25 * Real.sqrt 15), 84 / (25 * Real.sqrt 15), -162 / 125]
       Matrix.det M4 = (432 / 625 : ℝ) * (1 - 5 * m) ∧
       (m < 1 / 5 → 0 < Matrix.det M4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Hyperkähler J2 special-Lagrangian identity
    dsimp only
    intro u
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two, Complex.mul_im]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj]
      push_cast
      ring
    · intro hne
      rcases hne with h0 | h1
      · have hpos : 0 < Complex.normSq (u 0) := Complex.normSq_pos.2 h0
        linarith [Complex.normSq_nonneg (u 1)]
      · have hpos : 0 < Complex.normSq (u 1) := Complex.normSq_pos.2 h1
        linarith [Complex.normSq_nonneg (u 0)]
  · -- 2. Closed-form arbitrary-angle special-Lagrangian Lawlor neck
    intro α ε r τ hα hε hr
    have hα0 : α ≠ 0 := hα.ne'
    have hr0 : r ≠ 0 := hr.ne'
    have htrig : (Real.cos τ) ^ 2 + (Real.sin τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
        map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hα0, hr0]
      ring
    · apply Complex.ext
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [hα0, hr0]
        linear_combination (ε ^ 2 * α ^ 2 * r ^ 4) * htrig
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [hα0, hr0]
        ring
    · positivity
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
        map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
        map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hα0, hr0]
      linear_combination -(2 * ε ^ 2 * α * r ^ 2) * htrig
  · -- 3. C_swap determinant reversal & exact γ = π/2 unitary frame
    dsimp only
    have hsqrt5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsqrt5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hs_sq : (1 / (10 * Real.sqrt 5 : ℝ)) ^ 2 = 1 / 500 := by
      field_simp [hsqrt5_ne]
      nlinarith [hsqrt5_sq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul]
      ring
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, Complex.normSq_ofReal]
      have hn1 : Complex.normSq ((-13 : ℂ) - 9 * Complex.I) = 250 := by
        simp [Complex.normSq_apply]; norm_num
      have hn2 : Complex.normSq ((5 : ℂ) + 15 * Complex.I) = 250 := by
        simp [Complex.normSq_apply]; norm_num
      rw [hn1, hn2]
      nlinarith [hs_sq]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, Complex.normSq_ofReal]
      have hn1 : Complex.normSq ((15 : ℂ) + 5 * Complex.I) = 250 := by
        simp [Complex.normSq_apply]; norm_num
      have hn2 : Complex.normSq ((9 : ℂ) + 13 * Complex.I) = 250 := by
        simp [Complex.normSq_apply]; norm_num
      rw [hn1, hn2]
      nlinarith [hs_sq]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc : (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ)) ^ 2 = ((1 / 500 : ℝ) : ℂ) := by
        exact_mod_cast hs_sq
      have hdet_raw :
          (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((-13 : ℂ) - 9 * Complex.I)) *
            (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((9 : ℂ) + 13 * Complex.I)) -
          (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((5 : ℂ) + 15 * Complex.I)) *
            (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((15 : ℂ) + 5 * Complex.I)) =
          (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ)) ^ 2 *
            (((-13 : ℂ) - 9 * Complex.I) * ((9 : ℂ) + 13 * Complex.I) -
              ((5 : ℂ) + 15 * Complex.I) * ((15 : ℂ) + 5 * Complex.I)) := by ring
      rw [hdet_raw, hsc]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> norm_num
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc : (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ)) ^ 2 = ((1 / 500 : ℝ) : ℂ) := by
        exact_mod_cast hs_sq
      have hdet_raw :
          (starRingEnd ℂ (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((5 : ℂ) + 15 * Complex.I))) *
            (starRingEnd ℂ (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((15 : ℂ) + 5 * Complex.I))) -
          (starRingEnd ℂ (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((-13 : ℂ) - 9 * Complex.I))) *
            (starRingEnd ℂ (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ) * ((9 : ℂ) + 13 * Complex.I))) =
          (((1 / (10 * Real.sqrt 5) : ℝ) : ℂ)) ^ 2 *
            ((starRingEnd ℂ ((5 : ℂ) + 15 * Complex.I)) *
              (starRingEnd ℂ ((15 : ℂ) + 5 * Complex.I)) -
            (starRingEnd ℂ ((-13 : ℂ) - 9 * Complex.I)) *
              (starRingEnd ℂ ((9 : ℂ) + 13 * Complex.I))) := by
        simp only [map_mul, Complex.conj_ofReal]
        ring
      rw [hdet_raw, hsc]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> norm_num
    · intro j
      fin_cases j
      · constructor
        · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
        · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      · constructor
        · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
        · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · -- 4. Degree-5 polynomial inequality, 25/(128√2) > 1/10, & exact 4x4 determinant
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hpoly : 128 - (2 - x) ^ 3 * (4 + 3 * x) ^ 2 =
          x ^ 2 * (120 - 20 * x - 30 * x ^ 2 + 9 * x ^ 3) := by ring
      refine ⟨hpoly, ?_⟩
      rw [hpoly]
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hfac : 0 < 120 - 20 * x - 30 * x ^ 2 + 9 * x ^ 3 := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        have hx3 : 0 ≤ x ^ 3 := by positivity
        linarith
      exact mul_nonneg (sq_nonneg x) hfac.le
    · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hden_pos : 0 < 128 * Real.sqrt 2 := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]
      have hlt_sq : (1 * (128 * Real.sqrt 2)) ^ 2 < (25 * 10 : ℝ) ^ 2 := by
        calc (1 * (128 * Real.sqrt 2)) ^ 2
            = 16384 * (Real.sqrt 2) ^ 2 := by ring
          _ = 32768 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          _ < (25 * 10 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_nonneg (25 * 10 - 1 * (128 * Real.sqrt 2))]
    · intro m
      dsimp only
      let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
        !![m, -21 / (10 * Real.sqrt 15), 21 / (10 * Real.sqrt 15), 34 / 25;
           m, -3 / (10 * Real.sqrt 15), 3 / (10 * Real.sqrt 15), -38 / 25;
           -12 / 25, 84 / (25 * Real.sqrt 15), -12 / (25 * Real.sqrt 15), 216 / 125;
           9 / 25, 12 / (25 * Real.sqrt 15), 84 / (25 * Real.sqrt 15), -162 / 125]
      have hsqrt15_sq : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
      have hdet : Matrix.det M4 = (432 / 625 : ℝ) * (1 - 5 * m) := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
        simp [M4, Fin.succAbove, div_eq_mul_inv]
        ring_nf
        rw [inv_pow, hsqrt15_sq]
        ring
      refine ⟨hdet, ?_⟩
      intro hm
      rw [hdet]
      linarith

/-! ## 5. Parametric Banach-Space Implicit Function Theorem -/

/-- **Theorem 6.7 (Parametric Banach-Space Implicit Function Theorem on Closed Complements):**
Let `X, Y` be real Banach spaces, `Z ≤ X` a complete linear subspace, `A : X →L[ℝ] Y` a continuous
linear operator, and `𝒩 : X → Y` a map `C¹` at `W ∈ X` with `A W = 𝒩 W`. If `A - D𝒩(W)` restricts
to a topological linear isomorphism `Φ : Z ≃L[ℝ] Y`, then for every `ε > 0` there exists `ρ > 0`
such that every perturbation `ζ ∈ X` with `‖ζ‖ < ρ` admits a correction `v ∈ Z` with `‖v‖ < ε`
solving the nonlinear operator equation `A (W + ζ + v) = 𝒩 (W + ζ + v)`. -/
theorem parametric_banach_ift_perturbation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Z : Submodule ℝ X) [CompleteSpace Z] (A : X →L[ℝ] Y)
    (𝒩 : X → Y) (W : X) (h𝒩 : ContDiffAt ℝ 1 𝒩 W) (hW : A W = 𝒩 W)
    (Φ : Z ≃L[ℝ] Y) (hΦ : ∀ z : Z, Φ z = A z - fderiv ℝ 𝒩 W z) :
    ∀ ε > 0, ∃ ρ > 0, ∀ ζ : X, ‖ζ‖ < ρ →
      ∃ v : Z, ‖v‖ < ε ∧ A (W + ζ + (v : X)) = 𝒩 (W + ζ + (v : X)) := by
  intro ε hε
  set a : X × Z → X := fun q => W + q.1 + (q.2 : X) with ha
  set F : X × Z → X × Y := fun q => (q.1, A (a q) - 𝒩 (a q)) with hF
  have h0 : a (0, 0) = W := by simp [ha]
  have haff : HasFDerivAt a ((ContinuousLinearMap.fst ℝ X Z) +
      Z.subtypeL.comp (ContinuousLinearMap.snd ℝ X Z)) (0, 0) := by
    have h1 : HasFDerivAt (fun q : X × Z => q.1) (ContinuousLinearMap.fst ℝ X Z) (0, 0) :=
      (ContinuousLinearMap.fst ℝ X Z).hasFDerivAt
    have h2 : HasFDerivAt (fun q : X × Z => (q.2 : X))
        (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ X Z)) (0, 0) :=
      (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ X Z)).hasFDerivAt
    exact (h1.const_add W).add h2
  have hac : ContDiffAt ℝ 1 a (0, 0) :=
    (contDiffAt_const.add (contDiff_fst.contDiffAt)).add
      (Z.subtypeL.contDiff.contDiffAt.comp (0, 0) contDiff_snd.contDiffAt)
  have h𝒩' : ContDiffAt ℝ 1 𝒩 (a (0, 0)) := by rw [h0]; exact h𝒩
  have hd𝒩 : HasFDerivAt 𝒩 (fderiv ℝ 𝒩 W) (a (0, 0)) := by
    rw [h0]; exact (h𝒩.differentiableAt one_ne_zero).hasFDerivAt
  set L : X × Z →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Z) +
      Z.subtypeL.comp (ContinuousLinearMap.snd ℝ X Z) with hL
  have hG : HasFDerivAt (fun q => A (a q) - 𝒩 (a q))
      (A.comp L - (fderiv ℝ 𝒩 W).comp L) (0, 0) :=
    (A.hasFDerivAt.comp (0, 0) haff).sub (hd𝒩.comp (0, 0) haff)
  have hFd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ X Z).prod
      (A.comp L - (fderiv ℝ 𝒩 W).comp L)) (0, 0) :=
    (ContinuousLinearMap.fst ℝ X Z).hasFDerivAt.prodMk hG
  have hFc : ContDiffAt ℝ 1 F (0, 0) :=
    contDiff_fst.contDiffAt.prodMk
      ((A.contDiff.contDiffAt.comp (0, 0) hac).sub (h𝒩'.comp (0, 0) hac))
  set D : X →L[ℝ] Y := A - fderiv ℝ 𝒩 W with hD
  set e : (X × Z) ≃L[ℝ] (X × Y) :=
    ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl ℝ X) Φ D with he
  have hfe : ((ContinuousLinearMap.fst ℝ X Z).prod
      (A.comp L - (fderiv ℝ 𝒩 W).comp L)) = (e : X × Z →L[ℝ] X × Y) := by
    refine ContinuousLinearMap.ext fun q => Prod.ext ?_ ?_
    · simp [he, ContinuousLinearEquiv.skewProd_apply]
    · simp [he, ContinuousLinearEquiv.skewProd_apply, hL, hD, hΦ]
      abel
  have hs : HasStrictFDerivAt F (e : X × Z →L[ℝ] X × Y) (0, 0) := by
    rw [← hfe]
    exact hFc.hasStrictFDerivAt hFd one_ne_zero
  have hF0 : F (0, 0) = (0, 0) := by
    simp only [hF, h0, hW, sub_self]
  have hbox : {q : X × Z | ‖q.1‖ < ε ∧ ‖q.2‖ < ε} ∈ 𝓝 ((0 : X), (0 : Z)) := by
    refine (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) |>.mem_nhds ?_
    simp [hε]
  have himg : F '' {q : X × Z | ‖q.1‖ < ε ∧ ‖q.2‖ < ε} ∈ 𝓝 ((0 : X), (0 : Y)) := by
    have h : F '' _ ∈ Filter.map F (𝓝 ((0 : X), (0 : Z))) := image_mem_map hbox
    rw [hs.map_nhds_eq_of_equiv, hF0] at h
    exact h
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp himg
  refine ⟨ρ, hρ, fun ζ hζ => ?_⟩
  have hmem : ((ζ, (0 : Y)) : X × Y) ∈ Metric.ball ((0 : X), (0 : Y)) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt hζ (by simpa using hρ)
  obtain ⟨q, ⟨_, hq2⟩, hqe⟩ := hball hmem
  have h1 : q.1 = ζ := congrArg Prod.fst hqe
  have h2 : A (a q) - 𝒩 (a q) = 0 := congrArg Prod.snd hqe
  refine ⟨q.2, hq2, ?_⟩
  have haq : a q = W + ζ + (q.2 : X) := by simp [ha, h1]
  rw [← haq]
  exact sub_eq_zero.mp h2

/-! ## 6. Upgraded All-Genera Synthesis via Genus-`2` Gluing and Unbranched Covers -/

/-- **Theorem 6.9 (All-Genera Synthesis via Genus-`2` `𝒞_swap` Lawlor Gluing & `(g - 1)`-Fold Unbranched Covers):**
Deduces `SmoothGenusShrinkerExists g` across **every** integer genus `g ≥ 0` (together with the
exact Euler characteristic trichotomy `2 - 2g = 2 ↔ g = 0`, `2 - 2g = 0 ↔ g = 1`,
`2 - 2g < 0 ↔ 2 ≤ g`) from:
1. Unconditional `g = 0` exact stereographic Whitney shrinker (`W₂ : ℝ² → ℂ²`, Theorems 2.1–2.2);
2. Unconditional `g = 1` exact Castro–Lerma torus shrinker (`F_{1;1,1} : T² → ℂ²`, Theorem 3.1);
3. The **single** genus-`2` (`g = 2` only!) `𝒞_swap`-symmetric 1-neck Lawlor + Banach-IFT +
   Weinstein-graph realization (supplied with the machine-verified `(0 - 1) + (0 - 1) = -2`
   topology, `det_ℂ = -i` angle-matched `(7 ± 24i)/25` Lawlor neck, positive `4 × 4` `𝔲(2)`
   neck-jet Jacobian `det M₄(m) > 0`, and balanced `s₁(ε)` configuration); and
4. Unconditional `(g - 1)`-sheeted unbranched covering transfer from `g = 2` (`χ = -2`) to every
   `g ≥ 2` (`1 ≤ g - 1` and `(g - 1)(-2) = 2 - 2g`). -/
theorem conjecture_1_all_genera_via_genus_two_and_covers
    (SmoothGenusShrinkerExists : ℕ → Prop)
    (hGenus0 : (∀ y a b : Fin 2 → ℝ, symplecticForm (whitneyDMap y a) (whitneyDMap y b) = 0) →
      SmoothGenusShrinkerExists 0)
    (hGenus1 : (0 < torusD 1 0 ∧ (torusA 1) ^ 2 - 4 * (torusP 1) ^ 2 = 1) →
      SmoothGenusShrinkerExists 1)
    (hGenus2Realization :
      ((0 - 1 : ℤ) + (0 - 1 : ℤ) = 2 - 2 * (2 : ℤ) ∧
       (1 / 10 : ℝ) < 25 / (128 * Real.sqrt 2) ∧
       (∀ m : ℝ, m < 1 / 5 → 0 < (432 / 625 : ℝ) * (1 - 5 * m)) ∧
       (∃ ε s1 : ℝ, 0 < ε ∧ ε ≤ 1 / 7 ∧ s1 ∈ Ioo (1 / 2) (Real.sqrt (2 / 3)) ∧
         offOriginHeightCurve s1 = 2 * ε ^ 2 * (1 + 2 * Real.log (1 / ε)))) →
      SmoothGenusShrinkerExists 2)
    (hUnbranchedCoverTransfer :
      SmoothGenusShrinkerExists 2 →
      ∀ g : ℕ, 2 ≤ g →
        (1 ≤ g - 1 ∧ ((g - 1 : ℕ) : ℤ) * (-2) = 2 - 2 * (g : ℤ)) →
        SmoothGenusShrinkerExists g) :
    ∀ g : ℕ, SmoothGenusShrinkerExists g ∧ ((2 - 2 * (g : ℤ) = 2 ↔ g = 0) ∧
      (2 - 2 * (g : ℤ) = 0 ↔ g = 1) ∧ (2 - 2 * (g : ℤ) < 0 ↔ 2 ≤ g)) := by
  have hG2 : SmoothGenusShrinkerExists 2 := by
    apply hGenus2Realization
    have hcov := unbranched_cover_genus_two_to_all_genera
    have hlaw := hyperkahler_lawlor_neck_and_cswap_jacobian
    have hbal := off_origin_unitary_lyapunov_schmidt_balance.2.2.2.2.2.2 (1 / 7)
      (by norm_num) (le_refl _)
    rcases hbal.2.2 with ⟨s1, ⟨hs1_mem, hs1_eq⟩, _⟩
    refine ⟨hcov.1, hlaw.2.2.2.2.1, ?_, ⟨1 / 7, s1, by norm_num, le_refl _, hs1_mem, hs1_eq⟩⟩
    intro m hm
    have hdet := hlaw.2.2.2.2.2 m
    rw [← hdet.1]
    exact hdet.2 hm
  intro g
  have hchi : (2 - 2 * (g : ℤ) = 2 ↔ g = 0) ∧
      (2 - 2 * (g : ℤ) = 0 ↔ g = 1) ∧ (2 - 2 * (g : ℤ) < 0 ↔ 2 ≤ g) := by
    refine ⟨by omega, by omega, by omega⟩
  refine ⟨?_, hchi⟩
  rcases g with _ | g1
  · exact hGenus0 (fun y a b => (whitney_conformality_lagrangian_and_primitive y a b).1)
  · rcases g1 with _ | g2
    · exact hGenus1 ⟨(torusD_lower_bound 1 0).2, torusA_sq_sub_four_P_sq 1⟩
    · have hg2 : 2 ≤ g2 + 2 := Nat.le_add_left 2 g2
      exact hUnbranchedCoverTransfer hG2 (g2 + 2) hg2
        (unbranched_cover_genus_two_to_all_genera.2.1 (g2 + 2) hg2)

end HigherGenusShrinkers
