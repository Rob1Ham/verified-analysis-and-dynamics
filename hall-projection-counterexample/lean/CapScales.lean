import PhysicalPhases
noncomputable section
open HallTree HallGrid Real
namespace HallScales
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

private theorem Kpos (n : ℕ) : (0:ℝ)<scaleK n := by exact_mod_cast scaleK_pos n

/-- The base dimension `2^(40n²+162n+26)` is the one for which `d·h_n² = 1024·K` in the union-bound regime. -/
theorem base_radial_scale (hunion : ExtraDimensions.riccati = false) (n : ℕ) :
    (2:ℝ)^(40*n^2+162*n+26)*timeGap n n^2=1024*(scaleK n:ℝ) := by
  have k : (scaleK n:ℝ)=(2:ℝ)^(2*n+8) := by rw [scaleK_union hunion];norm_cast
  have gap : timeGap n n=1/16*((2:ℝ)^((2*n+8)*(10*n)))⁻¹ := by
    unfold timeGap gammaExp; simp only [hunion, Bool.false_eq_true, ↓reduceIte]
    rw [k,←pow_mul,inv_pow,←pow_mul]
  rw [k,gap,mul_pow,inv_pow,←pow_mul]
  have ex : 40*n^2+162*n+26=18+(2*n+8)+(2*n+8)*(10*n)*2 := by ring
  rw [ex,pow_add,pow_add];norm_num;field_simp <;> ring

/-- The relation between the dimension and the last time gap that the radial estimate uses:
`1024·K ≤ d·h_n²`, holding across both regimes. -/
theorem radial_scale (n : ℕ) :
    1024*(scaleK n:ℝ)≤(dimension n:ℝ)*timeGap n n^2 := radial_scale_grid n

theorem oscillation_scale (hunion : ExtraDimensions.riccati = false) (n j : ℕ) :
    timeGap n (j+1)*((scaleK n:ℝ)*(frequency n j:ℝ))^2=(scaleK n:ℝ)⁻¹^6 := by
  let k : ℝ := scaleK n
  have hK : 0<k := Kpos _
  have g : timeGap n (j+1)=timeGap n j*k⁻¹^10 := by
    have := timeGap_step_mul n j
    simpa [gammaExp, hunion, k] using this
  rw [g,mul_pow]
  have h := exact_frequency n j
  change _=k⁻¹^6
  calc _ = ((frequency n j:ℝ)^2*timeGap n j)*k^2*k⁻¹^10 := by dsimp [k];ring
       _ = k⁻¹^6 := by rw [h];change k^2*k^2*k⁻¹^10=k⁻¹^6;field_simp [hK.ne'] <;> ring

theorem lattice_scale (n : ℕ) :
    ∃ N : ℕ,0<N ∧ (scaleK n:ℝ)=16*(N:ℝ) := lattice_scale_grid n

theorem aggregate_error (hunion : ExtraDimensions.riccati = false) (n : ℕ) :
    (1:ℝ)/(8*scaleK n)+(size n:ℝ)*(1/(scaleK n:ℝ)+17/scaleK n+1/(scaleK n:ℝ)^2+
      8*(scaleK n:ℝ)⁻¹^6)≤1/(2:ℝ)^(n+2) := by
  let K : ℝ := scaleK n
  have kp : 0<K := Kpos _
  have k2 : 2≤K := by
    change (2:ℝ)≤scaleK n;exact_mod_cast two_le_scaleK n
  have T := size_formula n
  have tr : (size n:ℝ)≤(2:ℝ)^(n+1) := by exact_mod_cast (show size n≤2^(n+1) by omega)
  have einv : 1/K^2≤1/K := by gcongr;nlinarith
  have esix : 8*K⁻¹^6≤1/K := by
    rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) kp).mpr
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) k2 5
    rw [pow_succ K 5,one_mul]
    apply mul_le_mul_of_nonneg_right _ kp.le
    exact (by norm_num : (8:ℝ)≤2^5).trans p
  have total : 1/K+17/K+1/K^2+8*K⁻¹^6≤20/K := by linarith only [einv,esix,show 1/K+17/K+1/K+1/K=20/K by ring]
  have fr : 1/(8*K)≤1/K := by gcongr;linarith
  have km : K=(2:ℝ)^(n+1)*(2:ℝ)^(n+2)*32 := by
    dsimp [K];rw [scaleK_union hunion];push_cast
    rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,←pow_add,←pow_add];congr 1;omega
  change 1/(8*K)+(size n:ℝ)*_≤_
  have a := add_le_add fr (mul_le_mul tr total (by positivity) (by positivity))
  apply a.trans
  rw [show 1/K+(2:ℝ)^(n+1)*(20/K)=(1+20*(2:ℝ)^(n+1))/K by ring]
  rw [div_le_div_iff₀ kp (by positivity),km,one_mul]
  have big : 1≤(2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right big (show 0≤(2:ℝ)^(n+2) by positivity),
    mul_nonneg (show 0≤(2:ℝ)^(n+1) by positivity) (show 0≤(2:ℝ)^(n+2) by positivity)]

end HallScales
