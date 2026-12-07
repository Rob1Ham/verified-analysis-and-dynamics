import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false

noncomputable section
open Set NormedSpace
namespace HallGrid

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def lattice {d : ℕ} (k : Fin d → ℤ) : Vec d := WithLp.toLp 2 fun i => (k i : ℝ)

def isIndex {d : ℕ} (Q : ℕ) (k : Fin d → ℤ) : Prop :=
  k ≠ 0 ∧ ∀ i, -(Q:ℤ) ≤ k i ∧ k i ≤ Q

/-- A finite union of closed caps on the shells assigned to the integer vectors. -/
def obstacle {d : ℕ} (Q : ℕ) (chord : ℝ) (radius : (Fin d → ℤ) → ℝ) : Set (Vec d) :=
  {x | ∃ k, isIndex Q k ∧ ∃ θ : Vec d, ‖θ‖ = 1 ∧
    ‖θ-normalize (lattice k)‖ ≤ chord ∧ x = radius k • θ}

theorem finite_indices (d Q : ℕ) : {k : Fin d → ℤ | isIndex Q k}.Finite := by
  apply (Set.Finite.pi (fun _ : Fin d => Set.finite_Icc (-(Q:ℤ)) (Q:ℤ))).subset
  intro k hk i _
  exact hk.2 i

theorem rounding_cover {d Q : ℕ} (hQ : 0 < Q) (hmesh : Real.sqrt d / 2 < Q)
    (θ : Vec d) (hθ : ‖θ‖ = 1) :
    ∃ k, isIndex Q k ∧ ‖θ - normalize (lattice k)‖ ≤ Real.sqrt d / Q := by
  let k : Fin d → ℤ := fun i => round ((Q:ℝ)*θ i)
  let y := lattice k
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have he (i : Fin d) : |(Q:ℝ)*θ i - (k i : ℝ)| ≤ 1/2 := abs_sub_round _
  have hsq : ‖(Q:ℝ) • θ - y‖^2 ≤ (d:ℝ)*(1/2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (1/2:ℝ)^2 := Finset.sum_le_sum fun i _ => by
        change ((Q:ℝ)*θ i - (k i:ℝ))^2 ≤ _
        rw [← sq_abs]
        gcongr
        exact he i
      _ = _ := by simp
  have hs := Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity)
  have herr : ‖(Q:ℝ) • θ - y‖ ≤ Real.sqrt d/2 := by
    nlinarith [norm_nonneg ((Q:ℝ) • θ - y), Real.sqrt_nonneg (d:ℝ)]
  have hnorm : ‖(Q:ℝ) • θ‖ = Q := by simp [norm_smul, hθ]
  have hy : y ≠ 0 := by
    intro h
    rw [h,sub_zero,hnorm] at herr
    linarith
  have hk : k ≠ 0 := by
    intro h
    apply hy
    ext i
    change (k i : ℝ) = 0
    simp [h]
  refine ⟨k,⟨hk,?_⟩,?_⟩
  · intro i
    have hc := PiLp.norm_apply_le θ i
    rw [hθ,Real.norm_eq_abs,abs_le] at hc
    have hB := abs_le.mp (he i)
    have hL : -(Q:ℝ)-1 < (k i : ℝ) := by nlinarith [mul_nonneg hq.le (show 0 ≤ θ i+1 by linarith [hc.1])]
    have hR : (k i : ℝ) < (Q:ℝ)+1 := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-θ i by linarith [hc.2])]
    have hi : -(Q:ℤ)-1 < k i := by exact_mod_cast hL
    have hj : k i < (Q:ℤ)+1 := by exact_mod_cast hR
    omega
  · have hn : ‖normalize y‖ = 1 := norm_normalize hy
    have hdiff : ‖y-(Q:ℝ) • normalize y‖ ≤ Real.sqrt d/2 := by
      calc
        _ = ‖(‖y‖-(Q:ℝ)) • normalize y‖ := by rw [sub_smul, norm_smul_normalize]
        _ = |‖y‖-(Q:ℝ)| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
        _ ≤ ‖(Q:ℝ) • θ - y‖ := by
          simpa only [hnorm, abs_sub_comm ‖y‖] using abs_norm_sub_norm_le ((Q:ℝ) • θ) y
        _ ≤ _ := herr
    apply (le_div_iff₀ hq).mpr
    calc
      _ = ‖(Q:ℝ) • θ - (Q:ℝ) • normalize y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,abs_of_pos hq,mul_comm]
      _ ≤ ‖(Q:ℝ) • θ - y‖ + ‖y-(Q:ℝ) • normalize y‖ := by simpa only [dist_eq_norm] using dist_triangle ((Q:ℝ) • θ) y ((Q:ℝ) • normalize y)
      _ ≤ _ := by linarith

theorem radial_projection {d Q : ℕ} (hQ : 0 < Q) (hmesh : Real.sqrt d / 2 < Q)
    {chord : ℝ} (hc : Real.sqrt d / Q ≤ chord) (radius : (Fin d → ℤ) → ℝ)
    (hr : ∀ k, isIndex Q k → 0 < radius k) :
    NormedSpace.normalize '' obstacle Q chord radius = {θ : Vec d | ‖θ‖ = 1} := by
  ext θ
  constructor
  · rintro ⟨_, ⟨k,hk,v,hv,_,rfl⟩,rfl⟩
    rw [normalize_smul_of_pos (hr k hk)]
    change ‖NormedSpace.normalize v‖ = 1
    rw [NormedSpace.normalize, hv, inv_one, one_smul]
    exact hv
  · intro hθ
    obtain ⟨k,hk,hc'⟩ := rounding_cover hQ hmesh θ hθ
    refine ⟨radius k • θ, ⟨k,hk,θ,hθ,hc'.trans hc,rfl⟩, ?_⟩
    rw [normalize_smul_of_pos (hr k hk),NormedSpace.normalize,show ‖θ‖=1 from hθ]
    simp

end HallGrid
namespace HallGrid

/-- The ambient dimension offset and scale-regime selector of the depth-`n` construction.

It is a parameter of the whole construction, fixed once and passed implicitly: every file that
mentions `dimension` or the scale hierarchy carries `variable [HallGrid.ExtraDimensions]`.
Setting `riccati := false` gives the union-bound scales (`K = 2^(2n+8)`, `γ = 5`, base dimension
`2^(40n²+162n+26)`); setting `riccati := true` gives the filtration-Riccati scales (`K = 64n` for
`n ≥ 1`, `γ = 3`, base dimension `2^18 · (64n)^(12n+1)`). -/
class ExtraDimensions where
  /-- The number of additional coordinates above the base dimension. -/
  extra : ℕ
  /-- Scale regime selector (`false` = union bound, `true` = filtration Riccati). -/
  riccati : Bool := false

variable [ExtraDimensions]

/-- Frequency growth exponent `γ` (`3` in the Riccati regime, `5` in the union-bound regime). -/
def gammaExp : ℕ := if ExtraDimensions.riccati then 3 else 5

@[irreducible] def scaleK (n : ℕ) : ℕ :=
  if ExtraDimensions.riccati then 64 * max n 1 else 2 ^ (2 * n + 8)

def baseDimension (n : ℕ) : ℕ :=
  if ExtraDimensions.riccati then 2 ^ 18 * (scaleK n) ^ (12 * n + 1)
  else 2 ^ (40 * n ^ 2 + 162 * n + 26)

/-- The ambient dimension of the depth-`n` construction. -/
@[irreducible] def dimension (n : ℕ) : ℕ := baseDimension n + ExtraDimensions.extra

theorem dimension_def_gen (n : ℕ) :
    dimension n = baseDimension n + ExtraDimensions.extra := by rw [dimension]

theorem dimension_def (hunion : ExtraDimensions.riccati = false) (n : ℕ) :
    dimension n = 2 ^ (40 * n ^ 2 + 162 * n + 26) + ExtraDimensions.extra := by
  rw [dimension, baseDimension, hunion]; simp

theorem dimension_def_riccati (hric : ExtraDimensions.riccati = true) {n : ℕ} (hn : 1 ≤ n) :
    dimension n = 2 ^ 18 * (64 * n) ^ (12 * n + 1) + ExtraDimensions.extra := by
  rw [dimension, baseDimension, scaleK, hric, max_eq_left hn]; simp

theorem scaleK_union (hunion : ExtraDimensions.riccati = false) (n : ℕ) :
    scaleK n = 2 ^ (2 * n + 8) := by
  rw [scaleK, hunion]; simp

theorem scaleK_riccati (hric : ExtraDimensions.riccati = true) {n : ℕ} (hn : 1 ≤ n) :
    scaleK n = 64 * n := by
  rw [scaleK, hric, max_eq_left hn]; simp

theorem sixty_four_le_scaleK (n : ℕ) : 64 ≤ scaleK n := by
  rw [scaleK]
  split_ifs
  · have h1 : 1 ≤ max n 1 := le_max_right n 1
    omega
  · calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (2 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_le_scaleK (n : ℕ) : 2 ≤ scaleK n :=
  le_trans (by norm_num) (sixty_four_le_scaleK n)

theorem scaleK_pos (n : ℕ) : 0 < scaleK n :=
  lt_of_lt_of_le (by norm_num) (sixty_four_le_scaleK n)

theorem base_le_dimension_gen (n : ℕ) : baseDimension n ≤ dimension n := by
  rw [dimension]; exact Nat.le_add_right _ _

/-- Lower bound on the dimension in the union-bound regime. -/
theorem base_le_dimension (hunion : ExtraDimensions.riccati = false) (n : ℕ) :
    2 ^ (40 * n ^ 2 + 162 * n + 26) ≤ dimension n := by
  have h := base_le_dimension_gen n
  simpa [baseDimension, hunion] using h

theorem one_lt_dimension (n : ℕ) : 1 < dimension n := by
  have hbase : 1 < baseDimension n := by
    unfold baseDimension
    split_ifs
    · have hk : 1 ≤ scaleK n := Nat.one_le_of_lt (scaleK_pos n)
      have hp : 1 ≤ (scaleK n) ^ (12 * n + 1) := Nat.one_le_pow _ _ (scaleK_pos n)
      nlinarith [show 2 ≤ 2 ^ 18 by norm_num]
    · exact Nat.one_lt_pow (by omega) (by decide)
  exact lt_of_lt_of_le hbase (base_le_dimension_gen n)

theorem dimension_pos (n : ℕ) : 0 < dimension n := Nat.zero_lt_of_lt (one_lt_dimension n)

@[irreducible] def frequency (n i : ℕ) : ℕ := 4 * scaleK n ^ (gammaExp * i + 1)
@[irreducible] def mesh (n : ℕ) : ℕ := 4 * scaleK n * frequency n (n-1) * dimension n
def capChord (n : ℕ) : ℝ := 1 / (scaleK n * (frequency n (n-1):ℝ) * Real.sqrt (dimension n))
def timeGap (n i : ℕ) : ℝ := (1/16) * ((scaleK n : ℝ)⁻¹ ^ (2 * gammaExp)) ^ i

theorem frequency_pos (n i : ℕ) : 0 < frequency n i := by
  rw [frequency]
  exact Nat.mul_pos (by norm_num) (Nat.pow_pos (scaleK_pos n))

theorem frequency_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) : frequency n i ≤ frequency n j := by
  rw [frequency, frequency]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (scaleK_pos n)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left gammaExp hij) 1

theorem scaleK_le_frequency (n i : ℕ) : scaleK n ≤ frequency n i := by
  rw [frequency, pow_succ]
  have hp : 1 ≤ scaleK n ^ (gammaExp * i) := Nat.one_le_pow _ _ (scaleK_pos n)
  nlinarith

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  rw [mesh]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (scaleK_pos n))
    (frequency_pos n (n - 1))) (dimension_pos n)

theorem timeGap_zero (n : ℕ) : timeGap n 0 = 1 / 16 := by simp [timeGap]

theorem timeGap_pos_grid (n i : ℕ) : 0 < timeGap n i := by
  have hk : (0 : ℝ) < scaleK n := by exact_mod_cast scaleK_pos n
  unfold timeGap; positivity

theorem timeGap_step_mul (n i : ℕ) :
    timeGap n (i + 1) = timeGap n i * ((scaleK n : ℝ)⁻¹ ^ (2 * gammaExp)) := by
  unfold timeGap; rw [pow_succ]; ring

theorem gammaExp_pos : 3 ≤ gammaExp := by
  unfold gammaExp; split_ifs <;> omega

theorem timeGap_step_le_div_sixty_four (n i : ℕ) :
    timeGap n (i + 1) ≤ timeGap n i / 64 := by
  have hk : (64 : ℝ) ≤ scaleK n := by exact_mod_cast sixty_four_le_scaleK n
  have hinv : (scaleK n : ℝ)⁻¹ ≤ 1 / 64 := by rw [inv_eq_one_div]; gcongr
  have hg : 1 ≤ 2 * gammaExp := by have := gammaExp_pos; omega
  have hpow : (scaleK n : ℝ)⁻¹ ^ (2 * gammaExp) ≤ 1 / 64 := by
    calc (scaleK n : ℝ)⁻¹ ^ (2 * gammaExp)
        ≤ (1 / 64 : ℝ) ^ (2 * gammaExp) := by gcongr
      _ ≤ (1 / 64 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
      _ = 1 / 64 := pow_one _
  have hpos := (timeGap_pos_grid n i).le
  rw [timeGap_step_mul]
  nlinarith [mul_le_mul_of_nonneg_left hpow hpos]

theorem timeGap_step_le_half (n i : ℕ) : timeGap n (i + 1) ≤ timeGap n i / 2 := by
  have h64 := timeGap_step_le_div_sixty_four n i
  have hpos := (timeGap_pos_grid n i).le
  linarith

theorem exact_frequency_grid (n i : ℕ) :
    (frequency n i : ℝ) ^ 2 * timeGap n i = (scaleK n : ℝ) ^ 2 := by
  let k : ℝ := scaleK n
  have hk : 0 < k := by dsimp [k]; exact_mod_cast scaleK_pos n
  have freq : (frequency n i : ℝ) = 4 * k ^ (gammaExp * i) * k := by
    rw [frequency, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ (scaleK n : ℝ)]
    dsimp [k]; ring
  have gap : timeGap n i = (1 / 16) * (k ^ (2 * gammaExp * i))⁻¹ := by
    unfold timeGap; dsimp [k]; rw [← pow_mul, inv_pow]
  have e : (k ^ (gammaExp * i)) ^ 2 = k ^ (2 * gammaExp * i) := by
    rw [← pow_mul, show gammaExp * i * 2 = 2 * gammaExp * i by ring]
  rw [freq, gap, show (4 * k ^ (gammaExp * i) * k) ^ 2 = 16 * (k ^ (gammaExp * i)) ^ 2 * k ^ 2 by ring, e]
  field_simp [hk.ne'] <;> ring

theorem frequency_gap_grid (n i : ℕ) :
    4 * (frequency n i : ℝ) * (scaleK n : ℝ) ^ 2 * timeGap n (i + 1) ≤ 1 := by
  let K : ℝ := scaleK n
  have hk1 : 1 ≤ K := by dsimp [K]; exact_mod_cast Nat.one_le_of_lt (scaleK_pos n)
  have hk : 0 < K := by linarith
  have pid : ((K⁻¹) ^ (2 * gammaExp)) ^ (i + 1) = (K ^ (2 * gammaExp * (i + 1)))⁻¹ := by
    rw [← pow_mul, inv_pow]
  change 4 * (frequency n i : ℝ) * K ^ 2 * (1 / 16 * ((K⁻¹) ^ (2 * gammaExp)) ^ (i + 1)) ≤ 1
  rw [pid, frequency]
  push_cast
  change 4 * (4 * K ^ (gammaExp * i + 1)) * K ^ 2 * (1 / 16 * (K ^ (2 * gammaExp * (i + 1)))⁻¹) ≤ 1
  field_simp
  have hg := gammaExp_pos
  have hexp : gammaExp * i + 1 + 2 ≤ 2 * gammaExp * (i + 1) := by nlinarith
  have h := pow_le_pow_right₀ hk1 hexp
  rw [pow_add] at h
  linarith

theorem radial_scale_grid (n : ℕ) :
    1024 * (scaleK n : ℝ) ≤ (dimension n : ℝ) * (timeGap n n) ^ 2 := by
  have hd : (baseDimension n : ℝ) ≤ (dimension n : ℝ) := by exact_mod_cast base_le_dimension_gen n
  suffices hbase : (baseDimension n : ℝ) * (timeGap n n) ^ 2 = 1024 * (scaleK n : ℝ) by
    rw [← hbase]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  unfold baseDimension
  by_cases hric : ExtraDimensions.riccati = true
  · simp only [hric, ↓reduceIte]
    have hk : (0 : ℝ) < scaleK n := by exact_mod_cast scaleK_pos n
    have gap : timeGap n n = (1 / 16) * ((scaleK n : ℝ) ^ (6 * n))⁻¹ := by
      unfold timeGap gammaExp; simp only [hric, ↓reduceIte]
      rw [← pow_mul, inv_pow]
    rw [gap]
    push_cast
    rw [mul_pow, inv_pow, ← pow_mul, show 6 * n * 2 = 12 * n by ring,
      pow_succ (scaleK n : ℝ) (12 * n)]
    field_simp [hk.ne']
    ring
  · have hunion : ExtraDimensions.riccati = false := Bool.eq_false_iff.mpr hric
    simp only [hunion, Bool.false_eq_true, ↓reduceIte]
    have k : (scaleK n : ℝ) = (2 : ℝ) ^ (2 * n + 8) := by
      rw [scaleK_union hunion]; norm_cast
    have gap : timeGap n n = 1 / 16 * ((2 : ℝ) ^ ((2 * n + 8) * (10 * n)))⁻¹ := by
      unfold timeGap gammaExp; simp only [hunion, Bool.false_eq_true, ↓reduceIte]
      rw [k, ← pow_mul, inv_pow, ← pow_mul]
    rw [k, gap, mul_pow, inv_pow, ← pow_mul]
    have ex : 40 * n ^ 2 + 162 * n + 26 = 18 + (2 * n + 8) + (2 * n + 8) * (10 * n) * 2 := by ring
    push_cast
    rw [ex, pow_add, pow_add]; norm_num; field_simp; ring

theorem lattice_scale_grid (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ (scaleK n : ℝ) = 16 * (N : ℝ) := by
  by_cases hric : ExtraDimensions.riccati = true
  · refine ⟨4 * max n 1, by positivity, ?_⟩
    rw [scaleK, hric]; simp; push_cast; ring
  · have hunion : ExtraDimensions.riccati = false := Bool.eq_false_iff.mpr hric
    refine ⟨2 ^ (2 * n + 4), by positivity, ?_⟩
    rw [scaleK_union hunion]; push_cast
    rw [show 2 * n + 8 = (2 * n + 4) + 4 by omega, pow_add]; ring

theorem oscillation_scale_riccati (hric : ExtraDimensions.riccati = true) (n j : ℕ) :
    timeGap n (j + 1) * ((scaleK n : ℝ) * (frequency n j : ℝ)) ^ 2 = (scaleK n : ℝ)⁻¹ ^ 2 := by
  let k : ℝ := scaleK n
  have hK : 0 < k := by dsimp [k]; exact_mod_cast scaleK_pos n
  have g : timeGap n (j + 1) = timeGap n j * k⁻¹ ^ 6 := by
    have := timeGap_step_mul n j
    simpa [gammaExp, hric, k] using this
  rw [g, mul_pow]
  have h := exact_frequency_grid n j
  calc _ = ((frequency n j : ℝ) ^ 2 * timeGap n j) * k ^ 2 * k⁻¹ ^ 6 := by dsimp [k]; ring
       _ = k⁻¹ ^ 2 := by rw [h]; dsimp [k]; field_simp [hK.ne'] <;> ring

private def signAt (x : ℝ) : ℝ := if Even ⌊x⌋ then 1 else -1
omit [HallGrid.ExtraDimensions] in
private theorem sign_choice (x : ℝ) : signAt x = 1 ∨ signAt x = -1 := by
  unfold signAt; split
  · exact Or.inl rfl
  · exact Or.inr rfl

def letter (n i : ℕ) (k : Fin (dimension n) → ℤ) : ℝ :=
  if hi : i < dimension n then
    let phase := (frequency n i : ℝ) * Real.sqrt (dimension n) *
      NormedSpace.normalize (lattice k) ⟨i,hi⟩
    signAt phase
  else 1

def leafTime (n : ℕ) (k : Fin (dimension n) → ℤ) : ℝ :=
  3/8 + ∑ i ∈ Finset.range n, letter n i k * timeGap n i / 2

@[irreducible] def gridRank (n : ℕ) (k : Fin (dimension n) → ℤ) : ℕ :=
  ∑ i : Fin (dimension n), (k i + (mesh n : ℤ)).toNat *
    (2 * mesh n + 1) ^ (dimension n - 1 - i.val)

def shellRadius (n : ℕ) (k : Fin (dimension n) → ℤ) : ℝ :=
  Real.sqrt (leafTime n k + timeGap n n / 4 *
    ((gridRank n k : ℝ)+1)/(((2*mesh n+1)^dimension n:ℕ)+1 : ℝ))

private theorem k_bound (n : ℕ) : (2:ℝ) ≤ scaleK n := by
  exact_mod_cast two_le_scaleK n

private theorem gap_bounds (n i : ℕ) :
    0 ≤ timeGap n i ∧ timeGap n i ≤ 1/16 * (1/2:ℝ)^i := by
  constructor
  · exact (timeGap_pos_grid n i).le
  · induction i with
    | zero => simp [timeGap]
    | succ i ih =>
      have hstep := timeGap_step_le_half n i
      rw [pow_succ]
      linarith

private theorem shellRadius_pos (n : ℕ) (k : Fin (dimension n) → ℤ) : 0 < shellRadius n k := by
  have point (i : ℕ) : -(1/32 * (1/2:ℝ)^i) ≤ letter n i k * timeGap n i/2 := by
    have ⟨ha,hb⟩ := gap_bounds n i
    have hl : letter n i k = 1 ∨ letter n i k = -1 := by
      unfold letter
      split
      · exact sign_choice _
      · exact Or.inl rfl
    rcases hl with h|h <;> rw [h] <;> linarith
  have hs := Finset.sum_le_sum (s:=Finset.range n) (fun i _ => point i)
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,geom_sum_eq (show (1/2:ℝ) ≠ 1 by norm_num)] at hs
  have ht : 0 < leafTime n k := by
    unfold leafTime
    norm_num1 at hs
    nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) n]
  unfold shellRadius
  apply Real.sqrt_pos.2
  have := (gap_bounds n n).1
  positivity

set_option maxHeartbeats 800000 in
/-- Full radial projection for the particular cap union, including its leaf labels
and base-(2Q+1) shell offsets. The coordinate rounding is uniform in direction. -/
theorem constructed_full_projection (n : ℕ) :
    NormedSpace.normalize '' obstacle (mesh n) (capChord n) (shellRadius n) =
      {θ : Vec (dimension n) | ‖θ‖ = 1} := by
  have hd : 0 < dimension n := dimension_pos n
  have hK : 0 < scaleK n := scaleK_pos n
  have hL : 0 < frequency n (n-1) := frequency_pos n (n-1)
  have hS := Real.sqrt_pos.mpr (show (0:ℝ)<dimension n by exact_mod_cast hd)
  have hSQ := Real.sq_sqrt (show 0≤(dimension n:ℝ) by positivity)
  have hMQ : (mesh n : ℝ) = 4*(scaleK n:ℝ)*(frequency n (n-1):ℝ)*(dimension n:ℝ) := by
    unfold mesh
    push_cast
    rfl
  apply radial_projection (mesh_pos n) _ _ _ (fun k _ => shellRadius_pos n k)
  · have hd1 : (1:ℝ) ≤ dimension n := by exact_mod_cast hd
    have hk1 : (1:ℝ) ≤ scaleK n := by exact_mod_cast hK
    have hl1 : (1:ℝ) ≤ frequency n (n-1) := by exact_mod_cast hL
    have hsmall : Real.sqrt (dimension n) ≤ (dimension n:ℝ) := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (dimension n) + (dimension n:ℝ) by positivity), mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ (dimension n:ℝ) by positivity)]
    rw [hMQ]
    have hh : (1:ℝ)*1*(dimension n:ℝ) ≤ (scaleK n:ℝ)*(frequency n (n-1):ℝ)*(dimension n:ℝ) := by gcongr
    linarith
  · rw [hMQ,capChord]
    have hk : (0:ℝ)<scaleK n := by exact_mod_cast hK
    have hl : (0:ℝ)<frequency n (n-1) := by exact_mod_cast hL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (scaleK n : ℝ)*(frequency n (n-1):ℝ)*(Real.sqrt (dimension n))^2 := by ring
      _ = (scaleK n : ℝ)*(frequency n (n-1):ℝ)*(dimension n:ℝ) := by rw [hSQ]
      _ ≤ _ := by nlinarith [show 0 ≤ (scaleK n : ℝ)*(frequency n (n-1):ℝ)*(dimension n:ℝ) by positivity]

end HallGrid
namespace HallGrid
open Metric
/-- Compactness follows from the finite integer index set and continuity of dilation. -/
theorem obstacle_isCompact {d : ℕ} (Q : ℕ) (chord : ℝ) (r : (Fin d → ℤ) → ℝ) :
    IsCompact (obstacle Q chord r) := by
  let cap (k : Fin d → ℤ) : Set (Vec d) :=
    sphere 0 1 ∩ closedBall (NormedSpace.normalize (lattice k)) chord
  have eq : obstacle Q chord r =
      ⋃ k ∈ {k | isIndex Q k}, (fun x : Vec d => r k • x) '' cap k := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k,hk,θ,hu,hb,rfl⟩
      refine ⟨k,hk,θ,⟨?_,?_⟩,rfl⟩
      · simpa only [mem_sphere, dist_zero_right] using hu
      · exact hb
    · rintro ⟨k,hk,θ,⟨hu,hb⟩,rfl⟩
      refine ⟨k,hk,θ,?_,hb,rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hu
  rw [eq]
  exact (finite_indices d Q).isCompact_biUnion fun k _ =>
    ((isCompact_sphere (0:Vec d) 1).inter_right isClosed_closedBall).image
      (continuous_id.const_smul (r k))

theorem dimension_ge_depth [ExtraDimensions] (n : ℕ) : n ≤ dimension n := by
  have aux (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hp : 0 < 2^j := by positivity
      omega
  refine le_trans ?_ (base_le_dimension_gen n)
  unfold baseDimension
  split_ifs with hric
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · have hk : n ≤ scaleK n := by
        rw [scaleK_riccati hric hn]; omega
      have hp : scaleK n ≤ (scaleK n) ^ (12 * n + 1) :=
        Nat.le_self_pow (by omega) _
      calc n ≤ scaleK n := hk
        _ ≤ (scaleK n) ^ (12 * n + 1) := hp
        _ ≤ 2 ^ 18 * (scaleK n) ^ (12 * n + 1) :=
          Nat.le_mul_of_pos_left _ (by norm_num)
  · exact le_trans (by omega : n ≤ 40*n^2+162*n+26) (aux _)

end HallGrid
