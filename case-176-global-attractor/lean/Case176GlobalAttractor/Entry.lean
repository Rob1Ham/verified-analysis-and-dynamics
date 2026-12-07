/-
Entry into the box [9/10, 2] for x_{n+3} = (2 - β + β x_{n+2} + x_n) / (2 x_{n+1} + x_n),
0 < β ≤ 2, from arbitrary positive initial data.  This replaces the direct interval enumeration by three human-checkable lemmas:

* `two_step_upper_poly`  (Lemma U): three consecutive terms ≥ l force the term two
  steps later to be ≤ 1 + (1-l)(6l + β(2-β))/(9 l²);
* `small_core`           (Lemma S): for l ≤ 2/5, five consecutive terms ≥ l force the
  next term to be ≥ (11/10) l;
* `stage_core`           (Lemma H): a box-only two-step lower bound, applied fifteen
  times with explicit rational numbers (`stage_1` … `stage_15`).

Starting point: a compact absorbing-box variant (`AbsorbingBox.lean`; cf. Knopf & Huang 2007,
Theorem 1, with sharpened constants), which supplies some
positive tail lower bound.  End point: `convergence_of_tail_box` (`Results.lean`).
-/
import Case176GlobalAttractor.AbsorbingBox
import Case176GlobalAttractor.Results
import Case176GlobalAttractor.HardCase

namespace Case176GlobalAttractor

open Filter
open scoped Topology

/-! ## Lemma U: the two-step upper bound -/

theorem two_step_upper_poly {β l u v w : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hl : 0 < l)
    (hl1 : l ≤ 1) (hu : l ≤ u) (hv : l ≤ v) (hw : l ≤ w) :
    9 * l ^ 2 * ((2 - β + v) * (2 * v + u) + β * (2 - β + β * w + u))
      ≤ (9 * l ^ 2 + (1 - l) * (6 * l + β * (2 - β))) * ((2 * w + v) * (2 * v + u)) := by
  obtain ⟨p, p0, rfl⟩ : ∃ p, 0 ≤ p ∧ u = l + p := ⟨u - l, by linarith, by ring⟩
  obtain ⟨q, q0, rfl⟩ : ∃ q, 0 ≤ q ∧ v = l + q := ⟨v - l, by linarith, by ring⟩
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 ≤ r ∧ w = l + r := ⟨w - l, by linarith, by ring⟩
  have g0 : 0 ≤ 2 - β := by linarith
  have m0 : 0 ≤ 1 - l := by linarith
  have e1 : 0 ≤ (1 - l) * (β * (2 - β) + 6 * l) * (p * q) := by positivity
  have e2 : 0 ≤ 2 * ((1 - l) * (β * (2 - β)) + 3 * l ^ 2 + 6 * l) * (p * r) := by positivity
  have e3 : 0 ≤ 3 * β * l * (2 - β) * (1 - l) * p := by positivity
  have e4 : 0 ≤ 2 * (1 - l) * (β * (2 - β) + 6 * l) * q ^ 2 := by positivity
  have e5 : 0 ≤ 4 * ((1 - l) * (β * (2 - β)) + 3 * l ^ 2 + 6 * l) * (q * r) := by positivity
  have e6 : 0 ≤ 9 * l * (β * (2 - β) + β ^ 2 * l + 2 * l * (1 - l)) * q := by positivity
  have e7 : 0 ≤ 3 * l * (6 * l ^ 2 + 6 * l * (2 - β) + β * (l + 2) * (2 - β)) * r := by
    positivity
  nlinarith [e1, e2, e3, e4, e5, e6, e7]

/-! ## Orbit identities -/

variable {β : ℝ} {x : ℕ → ℝ}

theorem step_eq (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (n : ℕ) :
    x (n + 3) * (2 * x (n + 1) + x n) = 2 - β + β * x (n + 2) + x n := by
  have hd : 0 < 2 * x (n + 1) + x n := by linarith [hx.1 (n + 1), hx.1 n]
  rw [hx.2 n]
  unfold case176Step
  field_simp

theorem two_step_eq (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (n : ℕ) :
    x (n + 4) * ((2 * x (n + 2) + x (n + 1)) * (2 * x (n + 1) + x n))
      = (2 - β + x (n + 1)) * (2 * x (n + 1) + x n) + β * (2 - β + β * x (n + 2) + x n) := by
  have h0 := step_eq hx n
  have h1 := step_eq hx (n + 1)
  rw [show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
    show n + 1 + 2 = n + 3 by ring] at h1
  linear_combination (2 * x (n + 1) + x n) * h1 + β * h0

/-! ## Tail bounds -/

/-- `x` is eventually at least `l`. -/
def LateGe (x : ℕ → ℝ) (l : ℝ) : Prop := ∃ N, ∀ m ≥ N, l ≤ x m

/-- `x` is eventually at most `s`. -/
def LateLe (x : ℕ → ℝ) (s : ℝ) : Prop := ∃ N, ∀ m ≥ N, x m ≤ s

theorem LateGe.mono {l l' : ℝ} (h : LateGe x l) (hl : l' ≤ l) : LateGe x l' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun m hm => hl.trans (hN m hm)⟩

/-- Lemma U along an orbit, in the β-uniform form (β (2 - β) ≤ 1). -/
theorem late_upper (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 2) {l s : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hs : 9 * l ^ 2 + (1 - l) * (6 * l + 1) ≤ 9 * l ^ 2 * s) (h : LateGe x l) :
    ∃ N, (∀ m ≥ N, l ≤ x m) ∧ ∀ m ≥ N + 4, x m ≤ s := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, hN, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  have hu := hN n (by omega)
  have hv := hN (n + 1) (by omega)
  have hw := hN (n + 2) (by omega)
  have key := two_step_upper_poly hβ0 hβ2 hl hl1 hu hv hw
  have eq := two_step_eq hx n
  have hD : 0 < (2 * x (n + 2) + x (n + 1)) * (2 * x (n + 1) + x n) := by
    have := hx.1 n; have := hx.1 (n + 1); have := hx.1 (n + 2); positivity
  have hc : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (β - 1)]
  have hl2 : 0 < 9 * l ^ 2 := by positivity
  rw [← eq] at key
  have h1 : 9 * l ^ 2 * x (n + 4) ≤ 9 * l ^ 2 + (1 - l) * (6 * l + β * (2 - β)) := by
    have := key
    rw [show 9 * l ^ 2 * (x (n + 4) * ((2 * x (n + 2) + x (n + 1)) * (2 * x (n + 1) + x n)))
        = (9 * l ^ 2 * x (n + 4)) * ((2 * x (n + 2) + x (n + 1)) * (2 * x (n + 1) + x n)) by ring]
      at this
    exact le_of_mul_le_mul_right this hD
  have h2 : 9 * l ^ 2 * x (n + 4) ≤ 9 * l ^ 2 * s := by
    have : (1 - l) * (6 * l + β * (2 - β)) ≤ (1 - l) * (6 * l + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  exact le_of_mul_le_mul_left h2 hl2

/-! ## Lemma S: the lower bound for small `l` -/

/-- The hard case `v, w > 1` reduced to the certificate polynomial `hardG`. -/
theorem hardG_nonneg {l β u v : ℝ} (hl : 0 ≤ l) (hl2 : l ≤ 2 / 5) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hu : l ≤ u) (hv : 1 ≤ v) (hs : 2 * l * v ≤ 2 - β + β * u)
    (ht : 0 ≤ 2 + β * (v - 1) - 2 * u) :
    0 ≤ hardG l β (u - l) (v - 1) := by
  have hp : 0 ≤ u - l := by linarith
  have hq : 0 ≤ v - 1 := by linarith
  have hs' : 0 ≤ 2 - β + β * (l + (u - l)) - 2 * l * (1 + (v - 1)) := by
    have : l + (u - l) = u := by ring
    have : (1 + (v - 1)) = v := by ring
    simp only [*]; linarith
  have ht' : 0 ≤ 2 + β * (v - 1) - 2 * (l + (u - l)) := by
    have : l + (u - l) = u := by ring
    rw [this]; exact ht
  rcases le_total β 1 with h1 | h1
  · exact hardG_nonneg_1 hl (by linarith) hβ0 (by linarith) hp hq hs' ht'
  rcases le_total β (3 / 2) with h2 | h2
  · exact hardG_nonneg_2 hl (by linarith) (by linarith) (by linarith) hp hq hs' ht'
  rcases le_total l (1 / 4) with h3 | h3
  · exact hardG_nonneg_3 hl (by linarith) (by linarith) (by linarith) hp hq hs' ht'
  · exact hardG_nonneg_4 (by linarith) (by linarith) (by linarith) (by linarith) hp hq hs' ht'

/-- Lemma S.  `r, t, u, v, w, z, y` are seven consecutive terms of an orbit. -/
theorem small_core {l r t u v w z y : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hl : 0 < l)
    (hl2 : l ≤ 2 / 5) (hr : 0 < r) (ht : l ≤ t) (hu : l ≤ u) (hv : l ≤ v) (hw : l ≤ w)
    (hz : l ≤ z)
    (ev : v * (2 * t + r) = 2 - β + β * u + r) (ew : w * (2 * u + t) = 2 - β + β * v + t)
    (ez : z * (2 * v + u) = 2 - β + β * w + u) (ey : y * (2 * w + v) = 2 - β + β * z + v) :
    11 / 10 * l ≤ y := by
  have hD : 0 < 2 * w + v := by linarith
  have hE : 0 < 2 * v + u := by linarith
  -- the two-step identity
  have eN : y * ((2 * w + v) * (2 * v + u))
      = (2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (w - 1) := by
    linear_combination (2 * v + u) * ey + β * ez
  rcases le_or_gt w 1 with hw1 | hw1
  · -- Case I: w ≤ 1
    have h1 : 2 * l + v ≤ y * (2 * w + v) := by
      rw [ey]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - β) (by linarith : (0:ℝ) ≤ 1 - l),
        mul_nonneg hβ0 (by linarith : (0:ℝ) ≤ z - l)]
    have h2 : 11 / 10 * l * (2 * w + v) ≤ 2 * l + v := by nlinarith
    exact le_of_mul_le_mul_right (h2.trans h1) hD
  rcases le_or_gt v 1 with hv1 | hv1
  · -- Case II.a: w > 1 ≥ v
    have hz1 : 1 ≤ z := by
      have : 2 * v + u ≤ 2 - β + β * w + u := by nlinarith
      rw [← ez] at this
      by_contra hc
      push Not at hc
      nlinarith
    have h1 : 2 + v ≤ y * (2 * w + v) := by rw [ey]; nlinarith
    have h3 : 3 * l * w ≤ 2 + l := by
      have : w * (2 * l + t) ≤ 2 + t := by
        have : w * (2 * l + t) ≤ w * (2 * u + t) := by nlinarith
        nlinarith
      nlinarith
    have h2 : 11 / 10 * l * (2 * w + v) ≤ 2 + v := by nlinarith
    exact le_of_mul_le_mul_right (h2.trans h1) hD
  · -- Case II.b: v, w > 1
    have hσ : 2 * l * v ≤ 2 - β + β * u := by
      linarith only [ev, mul_nonneg (by linarith : (0:ℝ) ≤ v) (by linarith : (0:ℝ) ≤ t - l),
        mul_nonneg hr.le (by linarith : (0:ℝ) ≤ v - 1)]
    have hW : w * (2 * u + l) ≤ 2 - β + β * v + l := by
      linarith only [ew, mul_nonneg (by linarith : (0:ℝ) ≤ w - 1) (by linarith : (0:ℝ) ≤ t - l)]
    have hτ : 0 ≤ 2 + β * (v - 1) - 2 * u := by
      linarith only [hW, mul_nonneg (by linarith : (0:ℝ) ≤ w - 1) (by linarith : (0:ℝ) ≤ 2 * u + l)]
    have cert := hardG_nonneg hl.le hl2 hβ0 hβ2 hu hv1.le hσ hτ
    unfold hardG at cert
    -- `g w = N(w) - (11/10) l (2w+v)(2v+u)`, affine in `w`
    have g1 : 0 ≤ (2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (1 - 1)
        - 11 / 10 * l * ((2 * 1 + v) * (2 * v + u)) := by
      have a1 : (2 + v) * (2 * v) ≤ (2 + v) * (2 * v + u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a2 : 2 * β * (v - 1) ≤ 4 * (v - 1) := by
        have := mul_le_mul_of_nonneg_right hβ2 (by linarith : (0:ℝ) ≤ v - 1)
        linarith
      have a3 : 4 * (v - 1) ≤ 14 / 25 * ((2 + v) * (2 * v)) := by
        nlinarith only [sq_nonneg (v - 1)]
      have a4 : 14 / 25 * ((2 + v) * (2 * v + u)) ≤ (1 - 11 / 10 * l) * ((2 + v) * (2 * v + u)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith only [a1, a2, a3, a4]
    have gW : 0 ≤ (2 * u + l) * ((2 + v) * (2 * v + u) + 2 * β * (1 - v))
        + β ^ 2 * ((2 - β + β * v + l) - (2 * u + l))
        - 11 / 10 * l * ((2 * (2 - β + β * v + l) + v * (2 * u + l)) * (2 * v + u)) := by
      have e : (2 * u + l) * ((2 + v) * (2 * v + u) + 2 * β * (1 - v))
          + β ^ 2 * ((2 - β + β * v + l) - (2 * u + l))
          - 11 / 10 * l * ((2 * (2 - β + β * v + l) + v * (2 * u + l)) * (2 * v + u))
          = (2 + (1 + (v - 1))) * (2 * (1 + (v - 1)) + (l + (u - l))) * (2 * (l + (u - l)) + l)
            + 2 * β * (1 - (1 + (v - 1))) * (2 * (l + (u - l)) + l)
            + β ^ 2 * (2 + β * (v - 1) - 2 * (l + (u - l)))
            - 11 / 10 * l * ((2 * (1 + (v - 1)) + (l + (u - l)))
              * (2 * (2 - β + β * (1 + (v - 1)) + l) + (1 + (v - 1)) * (2 * (l + (u - l)) + l))) := by
        ring
      rw [e]; exact cert
    have hM : 0 < 2 * u + l := by linarith
    have hgap : 0 < (2 - β + β * v + l) - (2 * u + l) := by
      linarith only [hW, mul_pos (by linarith : (0:ℝ) < w - 1) hM]
    have hw' : 0 ≤ (2 - β + β * v + l) - (2 * u + l) * w := by
      linarith only [hW]
    have hg : 0 ≤ ((2 - β + β * v + l) - (2 * u + l))
        * ((2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (w - 1)
          - 11 / 10 * l * ((2 * w + v) * (2 * v + u))) := by
      have e : ((2 - β + β * v + l) - (2 * u + l))
          * ((2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (w - 1)
            - 11 / 10 * l * ((2 * w + v) * (2 * v + u)))
          = ((2 - β + β * v + l) - (2 * u + l) * w)
              * ((2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (1 - 1)
                - 11 / 10 * l * ((2 * 1 + v) * (2 * v + u)))
            + (w - 1) * ((2 * u + l) * ((2 + v) * (2 * v + u) + 2 * β * (1 - v))
              + β ^ 2 * ((2 - β + β * v + l) - (2 * u + l))
              - 11 / 10 * l * ((2 * (2 - β + β * v + l) + v * (2 * u + l)) * (2 * v + u))) := by
        ring
      rw [e]
      exact add_nonneg (mul_nonneg hw' g1) (mul_nonneg (by linarith) gW)
    have hg'' : 0 ≤ (2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (w - 1)
        - 11 / 10 * l * ((2 * w + v) * (2 * v + u)) := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg hgap hc
      linarith
    rw [← eN] at hg''
    have : 11 / 10 * l * ((2 * w + v) * (2 * v + u)) ≤ y * ((2 * w + v) * (2 * v + u)) := by
      linarith
    exact le_of_mul_le_mul_right this (mul_pos hD hE)

set_option linter.unusedSimpArgs false in
theorem small_step (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 2) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2 / 5) (h : LateGe x l) :
    LateGe x (11 / 10 * l) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 6, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 6 := ⟨m - 6, by omega⟩
  have e0 := step_eq hx n
  have e1 := step_eq hx (n + 1)
  have e2 := step_eq hx (n + 2)
  have e3 := step_eq hx (n + 3)
  simp only [show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
    show n + 1 + 2 = n + 3 by ring, show n + 2 + 3 = n + 5 by ring,
    show n + 2 + 1 = n + 3 by ring, show n + 2 + 2 = n + 4 by ring,
    show n + 3 + 3 = n + 6 by ring, show n + 3 + 1 = n + 4 by ring] at e1 e2 e3
  exact small_core hβ0 hβ2 hl hl2 (hx.1 n) (hN _ (by omega)) (hN _ (by omega))
    (hN _ (by omega)) (hN _ (by omega)) (hN _ (by omega)) e0 e1 e2 e3

/-- From the initial positive tail lower bound to the tail bound `2/5`. -/
theorem reach_two_fifths (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 < β)
    (hβ2 : β ≤ 2) : LateGe x (2 / 5) := by
  set L := variantLower (2 - β) β 2 with hL
  have hLpos : 0 < L := variantLower_pos (by linarith) hβ0 (by norm_num)
  have h0 : LateGe x L := by
    obtain hbox := variant_compact_absorbing_box (by linarith) hβ0 (by norm_num) hx
    exact ⟨11, fun m hm => (hbox m hm).1⟩
  have hk : ∀ k : ℕ, LateGe x (min (2 / 5) ((11 / 10 : ℝ) ^ k * L)) := by
    intro k
    induction k with
    | zero => exact h0.mono (by simp)
    | succ k ih =>
      by_cases hc : (11 / 10 : ℝ) ^ k * L ≤ 2 / 5
      · have ha : min (2 / 5) ((11 / 10 : ℝ) ^ k * L) = (11 / 10 : ℝ) ^ k * L :=
          min_eq_right hc
        rw [ha] at ih
        have := small_step hx hβ0.le hβ2 (by positivity) hc ih
        refine this.mono ?_
        rw [pow_succ]
        exact (min_le_right _ _).trans (le_of_eq (by ring))
      · push Not at hc
        have ha : min (2 / 5) ((11 / 10 : ℝ) ^ k * L) = 2 / 5 := min_eq_left hc.le
        rw [ha] at ih
        exact ih.mono (min_le_left _ _)
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (2 / 5 / L) (by norm_num : (1 : ℝ) < 11 / 10)
  have : 2 / 5 ≤ (11 / 10 : ℝ) ^ k * L := by
    rw [div_lt_iff₀ hLpos] at hk'; linarith
  have h2 := hk k
  rwa [min_eq_left this] at h2

/-! ## Lemma H: the box-only two-step lower bound -/

theorem corner_s {β s l' u0 v : ℝ} (hs1 : 1 < s)
    (hc : 0 ≤ (s - 1) * ((2 + v) * (2 * v + u0) - l' * (2 * s + v) * (2 * v + u0)) - (v - 1) ^ 2) :
    0 ≤ (2 + v) * (2 * v + u0) + 2 * β * (1 - v) + β ^ 2 * (s - 1)
      - l' * ((2 * s + v) * (2 * v + u0)) := by
  have h : (s - 1) * ((2 + v) * (2 * v + u0) + 2 * β * (1 - v) + β ^ 2 * (s - 1)
      - l' * ((2 * s + v) * (2 * v + u0)))
      = ((s - 1) * ((2 + v) * (2 * v + u0) - l' * (2 * s + v) * (2 * v + u0)) - (v - 1) ^ 2)
        + (β * (s - 1) - (v - 1)) ^ 2 := by ring
  have : 0 ≤ (s - 1) * ((2 + v) * (2 * v + u0) + 2 * β * (1 - v) + β ^ 2 * (s - 1)
      - l' * ((2 * s + v) * (2 * v + u0))) := by
    rw [h]; exact add_nonneg hc (sq_nonneg _)
  by_contra hcon; push Not at hcon
  have := mul_neg_of_pos_of_neg (by linarith : (0:ℝ) < s - 1) hcon
  linarith

theorem corner_l {β l l' u0 v : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hl1 : l ≤ 1) (hv : l ≤ v)
    (hc : 0 ≤ (2 + v) * (2 * v + u0) - l' * (2 * l + v) * (2 * v + u0) - 4 * (v - l)) :
    0 ≤ (2 + v) * (2 * v + u0) + 2 * β * (1 - v) + β ^ 2 * (l - 1)
      - l' * ((2 * l + v) * (2 * v + u0)) := by
  have h : (2 + v) * (2 * v + u0) + 2 * β * (1 - v) + β ^ 2 * (l - 1)
      - l' * ((2 * l + v) * (2 * v + u0))
      = ((2 + v) * (2 * v + u0) - l' * (2 * l + v) * (2 * v + u0) - 4 * (v - l))
        + (2 - β) * (2 * (v - l) + β * (1 - l)) := by ring
  rw [h]
  exact add_nonneg hc (mul_nonneg (by linarith) (by nlinarith))

/-- Lemma H.  If `u, v, w ∈ [l, s]` and four quadratic inequalities in one variable hold,
the two-step image `y` of `(u, v, w)` is at least `l'`, for every `β ∈ [0, 2]`. -/
theorem stage_core {β l s l' u v w y : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hl : 0 < l)
    (hl1 : l ≤ 1) (hs1 : 1 < s)
    (c1 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (s - 1) * ((2 + v) * (2 * v + l) - l' * (2 * s + v) * (2 * v + l)) - (v - 1) ^ 2)
    (c2 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (s - 1) * ((2 + v) * (2 * v + s) - l' * (2 * s + v) * (2 * v + s)) - (v - 1) ^ 2)
    (c3 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (2 + v) * (2 * v + l) - l' * (2 * l + v) * (2 * v + l) - 4 * (v - l))
    (c4 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (2 + v) * (2 * v + s) - l' * (2 * l + v) * (2 * v + s) - 4 * (v - l))
    (hu : l ≤ u) (hu' : u ≤ s) (hv : l ≤ v) (hv' : v ≤ s) (hw : l ≤ w) (hw' : w ≤ s)
    (eN : y * ((2 * w + v) * (2 * v + u))
      = (2 + v) * (2 * v + u) + 2 * β * (1 - v) + β ^ 2 * (w - 1)) :
    l' ≤ y := by
  -- P is bilinear in (u, w): interpolate between the four corners
  set P : ℝ → ℝ → ℝ := fun a b => (2 + v) * (2 * v + a) + 2 * β * (1 - v) + β ^ 2 * (b - 1)
      - l' * ((2 * b + v) * (2 * v + a)) with hP
  have pls := corner_s (β := β) hs1 (c1 v hv hv')
  have pss := corner_s (β := β) hs1 (c2 v hv hv')
  have pll := corner_l (u0 := l) hβ0 hβ2 hl1 hv (c3 v hv hv')
  have psl := corner_l (u0 := s) hβ0 hβ2 hl1 hv (c4 v hv hv')
  have hsl : 0 < s - l := by linarith
  have interp : (s - l) ^ 2 * P u w
      = (s - u) * (s - w) * P l l + (s - u) * (w - l) * P l s
        + (u - l) * (s - w) * P s l + (u - l) * (w - l) * P s s := by
    simp only [hP]; ring
  have hPuw : 0 ≤ P u w := by
    have h0 : 0 ≤ (s - l) ^ 2 * P u w := by
      rw [interp]
      have a1 : 0 ≤ s - u := by linarith
      have a2 : 0 ≤ s - w := by linarith
      have a3 : 0 ≤ u - l := by linarith
      have a4 : 0 ≤ w - l := by linarith
      simp only [hP]
      apply add_nonneg (add_nonneg (add_nonneg _ _) _) _
      · exact mul_nonneg (mul_nonneg a1 a2) pll
      · exact mul_nonneg (mul_nonneg a1 a4) pls
      · exact mul_nonneg (mul_nonneg a3 a2) psl
      · exact mul_nonneg (mul_nonneg a3 a4) pss
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < (s - l) ^ 2) hc
    linarith
  simp only [hP] at hPuw
  have hD : 0 < (2 * w + v) * (2 * v + u) := by
    have : 0 < 2 * w + v := by linarith
    have : 0 < 2 * v + u := by linarith
    positivity
  rw [← eN] at hPuw
  exact le_of_mul_le_mul_right (by linarith) hD

theorem stage (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    {l s l' : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hs1 : 1 < s)
    (hs : 9 * l ^ 2 + (1 - l) * (6 * l + 1) ≤ 9 * l ^ 2 * s)
    (c1 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (s - 1) * ((2 + v) * (2 * v + l) - l' * (2 * s + v) * (2 * v + l)) - (v - 1) ^ 2)
    (c2 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (s - 1) * ((2 + v) * (2 * v + s) - l' * (2 * s + v) * (2 * v + s)) - (v - 1) ^ 2)
    (c3 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (2 + v) * (2 * v + l) - l' * (2 * l + v) * (2 * v + l) - 4 * (v - l))
    (c4 : ∀ v : ℝ, l ≤ v → v ≤ s →
      0 ≤ (2 + v) * (2 * v + s) - l' * (2 * l + v) * (2 * v + s) - 4 * (v - l))
    (h : LateGe x l) : LateGe x l' := by
  obtain ⟨N, hlo, hhi⟩ := late_upper hx hβ0 hβ2 hl hl1 hs h
  refine ⟨N + 8, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  have eq := two_step_eq hx n
  have eN : x (n + 4) * ((2 * x (n + 2) + x (n + 1)) * (2 * x (n + 1) + x n))
      = (2 + x (n + 1)) * (2 * x (n + 1) + x n) + 2 * β * (1 - x (n + 1))
        + β ^ 2 * (x (n + 2) - 1) := by rw [eq]; ring
  exact stage_core hβ0 hβ2 hl hl1 hs1 c1 c2 c3 c4 (hlo n (by omega)) (hhi n (by omega))
    (hlo _ (by omega)) (hhi _ (by omega)) (hlo _ (by omega)) (hhi _ (by omega)) eN

/-! ## The fifteen stages -/

/-- Stage 1: tail bound `2/5` gives tail bound `41/100` (upper bound `121/50`). -/
theorem stage_1 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (2/5:ℝ)) : LateGe x (41/100:ℝ) :=
  stage (l := (2/5:ℝ)) (s := (121/50:ℝ)) (l' := (41/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-74357/42225:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-67863/22520:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (21/118:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-3859/11800:ℝ))]) h

/-- Stage 2: tail bound `41/100` gives tail bound `43/100` (upper bound `47/20`). -/
theorem stage_2 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (41/100:ℝ)) : LateGe x (43/100:ℝ) :=
  stage (l := (41/100:ℝ)) (s := (47/20:ℝ)) (l' := (43/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-5867/2800:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-30013/8624:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (943/4560:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-6343/22800:ℝ))]) h

/-- Stage 3: tail bound `43/100` gives tail bound `9/20` (upper bound `223/100`). -/
theorem stage_3 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (43/100:ℝ)) : LateGe x (9/20:ℝ) :=
  stage (l := (43/100:ℝ)) (s := (223/100:ℝ)) (l' := (9/20:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-90947/28240:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-27931/5648:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (43/176:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-181/880:ℝ))]) h

/-- Stage 4: tail bound `9/20` gives tail bound `47/100` (upper bound `53/25`). -/
theorem stage_4 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (9/20:ℝ)) : LateGe x (47/100:ℝ) :=
  stage (l := (9/20:ℝ)) (s := (53/25:ℝ)) (l' := (47/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-142703/23400:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-1137/130:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (243/848:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-347/2650:ℝ))]) h

/-- Stage 5: tail bound `47/100` gives tail bound `1/2` (upper bound `101/50`). -/
theorem stage_5 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (47/100:ℝ)) : LateGe x (1/2:ℝ) :=
  stage (l := (47/100:ℝ)) (s := (101/50:ℝ)) (l' := (1/2:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-21989/400:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-14947/200:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (141/400:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (-7/200:ℝ))]) h

/-- Stage 6: tail bound `1/2` gives tail bound `27/50` (upper bound `189/100`). -/
theorem stage_6 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (1/2:ℝ)) : LateGe x (27/50:ℝ) :=
  stage (l := (1/2:ℝ)) (s := (189/100:ℝ)) (l' := (27/50:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (85/184:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (1053/9200:ℝ))]) h

/-- Stage 7: tail bound `27/50` gives tail bound `29/50` (upper bound `7/4`). -/
theorem stage_7 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (27/50:ℝ)) : LateGe x (29/50:ℝ) :=
  stage (l := (27/50:ℝ)) (s := (7/4:ℝ)) (l' := (29/50:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (171/280:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (863/2800:ℝ))]) h

/-- Stage 8: tail bound `29/50` gives tail bound `31/50` (upper bound `163/100`). -/
theorem stage_8 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (29/50:ℝ)) : LateGe x (31/50:ℝ) :=
  stage (l := (29/50:ℝ)) (s := (163/100:ℝ)) (l' := (31/50:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (609/760:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (819/1520:ℝ))]) h

/-- Stage 9: tail bound `31/50` gives tail bound `67/100` (upper bound `38/25`). -/
theorem stage_9 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (31/50:ℝ)) : LateGe x (67/100:ℝ) :=
  stage (l := (31/50:ℝ)) (s := (38/25:ℝ)) (l' := (67/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (1457/1320:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (29/33:ℝ))]) h

/-- Stage 10: tail bound `67/100` gives tail bound `18/25` (upper bound `71/50`). -/
theorem stage_10 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (67/100:ℝ)) : LateGe x (18/25:ℝ) :=
  stage (l := (67/100:ℝ)) (s := (71/50:ℝ)) (l' := (18/25:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (871/560:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (383/280:ℝ))]) h

/-- Stage 11: tail bound `18/25` gives tail bound `77/100` (upper bound `33/25`). -/
theorem stage_11 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (18/25:ℝ)) : LateGe x (77/100:ℝ) :=
  stage (l := (18/25:ℝ)) (s := (33/25:ℝ)) (l' := (77/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (513/230:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (957/460:ℝ))]) h

/-- Stage 12: tail bound `77/100` gives tail bound `81/100` (upper bound `5/4`). -/
theorem stage_12 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (77/100:ℝ)) : LateGe x (81/100:ℝ) :=
  stage (l := (77/100:ℝ)) (s := (5/4:ℝ)) (l' := (81/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (4697/1520:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (22573/7600:ℝ))]) h

/-- Stage 13: tail bound `81/100` gives tail bound `17/20` (upper bound `119/100`). -/
theorem stage_13 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (81/100:ℝ)) : LateGe x (17/20:ℝ) :=
  stage (l := (81/100:ℝ)) (s := (119/100:ℝ)) (l' := (17/20:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (351/80:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (1717/400:ℝ))]) h

/-- Stage 14: tail bound `17/20` gives tail bound `22/25` (upper bound `23/20`). -/
theorem stage_14 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (17/20:ℝ)) : LateGe x (22/25:ℝ) :=
  stage (l := (17/20:ℝ)) (s := (23/20:ℝ)) (l' := (22/25:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (289/48:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (1427/240:ℝ))]) h

/-- Stage 15: tail bound `22/25` gives tail bound `91/100` (upper bound `111/100`). -/
theorem stage_15 (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h : LateGe x (22/25:ℝ)) : LateGe x (91/100:ℝ) :=
  stage (l := (22/25:ℝ)) (s := (111/100:ℝ)) (l' := (91/100:ℝ)) hx hβ0 hβ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (781/90:ℝ))])
    (fun v h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sub_nonneg.2 h1, sub_nonneg.2 h2, sq_nonneg (v - (31033/3600:ℝ))]) h

/-- The fifteen stages chained: from a tail lower bound `2/5` to `91/100`. -/
theorem stages_chain (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (h0 : LateGe x (2/5 : ℝ)) : LateGe x (91/100:ℝ) := by
  have h1 := stage_1 hx hβ0 hβ2 h0
  have h2 := stage_2 hx hβ0 hβ2 h1
  have h3 := stage_3 hx hβ0 hβ2 h2
  have h4 := stage_4 hx hβ0 hβ2 h3
  have h5 := stage_5 hx hβ0 hβ2 h4
  have h6 := stage_6 hx hβ0 hβ2 h5
  have h7 := stage_7 hx hβ0 hβ2 h6
  have h8 := stage_8 hx hβ0 hβ2 h7
  have h9 := stage_9 hx hβ0 hβ2 h8
  have h10 := stage_10 hx hβ0 hβ2 h9
  have h11 := stage_11 hx hβ0 hβ2 h10
  have h12 := stage_12 hx hβ0 hβ2 h11
  have h13 := stage_13 hx hβ0 hβ2 h12
  have h14 := stage_14 hx hβ0 hβ2 h13
  have h15 := stage_15 hx hβ0 hβ2 h14
  exact h15

/-! ## Entry into [9/10, 2] and convergence -/

theorem entry_box (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 < β)
    (hβ2 : β ≤ 2) : ∃ N, ∀ n ≥ N, (9 / 10 : ℝ) ≤ x n ∧ x n ≤ 2 := by
  have h := stages_chain hx hβ0.le hβ2 (reach_two_fifths hx hβ0 hβ2)
  obtain ⟨N, hlo, hhi⟩ := late_upper hx hβ0.le hβ2 (l := 91 / 100) (s := 27 / 25)
    (by norm_num) (by norm_num) (by norm_num) h
  exact ⟨N + 4, fun n hn => ⟨by linarith [hlo n (by omega)], by linarith [hhi n hn]⟩⟩

theorem converges (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 < β)
    (hβ2 : β ≤ 2) : Tendsto x atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := entry_box hx hβ0 hβ2
  exact convergence_of_tail_box β hβ0 hβ2 hx N hN

end Case176GlobalAttractor
