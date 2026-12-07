import ShellSeparation
import Connected
import CapInterior

noncomputable section
open Set NormedSpace Metric
namespace HallGrid
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

private theorem chord_le_one (n : ℕ) : capChord n≤1 := by
  have hK : 1≤scaleK n := Nat.one_le_of_lt (scaleK_pos n)
  have hF : 1≤frequency n (n-1) := Nat.one_le_of_lt (frequency_pos n (n-1))
  have hD : 1≤dimension n := Nat.one_le_of_lt (dimension_pos n)
  have hS : 1≤Real.sqrt (dimension n) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤dimension n by exact_mod_cast hD)
  have hk : (1:ℝ)≤scaleK n := by exact_mod_cast hK
  have hf : (1:ℝ)≤frequency n (n-1) := by exact_mod_cast hF
  have hprod : 1≤(scaleK n:ℝ)*frequency n (n-1)*Real.sqrt (dimension n) := by
    calc (1:ℝ) = 1*1*1 := by norm_num
         _ ≤ _ := by gcongr
  exact (div_le_one (by linarith : 0<(scaleK n:ℝ)*frequency n (n-1)*Real.sqrt (dimension n))).2 hprod

private theorem center_norm {n : ℕ} {k : Fin (dimension n) → ℤ} (hk : isIndex (mesh n) k) :
    ‖normalize (lattice k)‖=1 := by
  apply norm_normalize
  intro he
  apply hk.1
  funext i
  have eq := congrArg (fun v : Vec (dimension n) => v i) he
  change (k i:ℝ) = 0 at eq
  exact_mod_cast eq

private theorem obstacle_norm {n : ℕ} {x : Vec (dimension n)} :
    x∈obstacle (mesh n) (capChord n) (shellRadius n) →
    ∃ k,isIndex (mesh n) k ∧ ‖x‖=shellRadius n k := by
  rintro ⟨k,hk,θ,hθ,_,rfl⟩
  have hr := (radius_bounds hk).1
  exact ⟨k,hk,by simp [norm_smul,hθ,abs_of_pos (by linarith : 0<shellRadius n k)]⟩

theorem punctured_ball_pathConnected (n : ℕ) :
    IsPathConnected (ball (0:Vec (dimension n)) 1 \ obstacle (mesh n) (capChord n) (shellRadius n)) := by
  have hdnat : 1<dimension n := one_lt_dimension n
  have hd : 1<Module.rank ℝ (Vec (dimension n)) := Module.one_lt_rank_of_one_lt_finrank (by simpa using hdnat)
  let D := shellRadius n '' {k | isIndex (mesh n) k}
  have hf : D.Finite := (finite_indices (dimension n) (mesh n)).image _
  apply HallTopology.connected_complement hd (obstacle_isCompact ..).isClosed hf
  · intro x hx;obtain ⟨k,hk,h⟩ := obstacle_norm hx; exact ⟨k,hk,h.symm⟩
  intro r _
  by_cases exists_idx : ∃ k,isIndex (mesh n) k ∧ shellRadius n k=|r|
  · obtain ⟨k,hk,he⟩ := exists_idx
    let v := normalize (lattice k)
    have hV : ‖v‖=1 := center_norm hk
    have hr : 0 < |r| := by have := (radius_bounds hk).1;linarith
    have avoid : |r| • (-v) ∉ obstacle (mesh n) (capChord n) (shellRadius n) := by
      rintro ⟨k',hk',θ,hθ,cap,point⟩
      have hR := (radius_bounds hk').1
      have hn := congrArg norm point
      simp only [norm_smul,Real.norm_eq_abs,abs_abs,norm_neg,hV,hθ,mul_one,
        abs_of_pos (by linarith : 0<shellRadius n k')] at hn
      have eq := shellRadius_injOn n hk hk' (he.trans hn)
      subst k'
      rw [he] at point
      have hh : -v=θ := (smul_right_injective _ hr.ne') point
      rw [←hh] at cap
      change ‖-v-v‖≤capChord n at cap
      rw [show -v-v=(-2:ℝ) • v by rw [show (-2:ℝ)= -1-1 by norm_num,sub_smul,one_smul,neg_one_smul],
        norm_smul,hV] at cap
      norm_num at cap
      linarith [chord_le_one n]
    rcases le_total 0 r with h|h
    · exact ⟨-v,by simp [hV],by simpa only [abs_of_nonneg h] using avoid⟩
    · exact ⟨v,hV,by simpa only [abs_of_nonpos h,neg_smul,smul_neg,neg_neg] using avoid⟩
  · obtain ⟨v,hv⟩ := (isPathConnected_sphere hd (0:Vec (dimension n)) (show 0≤(1:ℝ) by norm_num)).nonempty
    have hn : ‖v‖=1 := by simpa [mem_sphere] using hv
    refine ⟨v,hn,?_⟩;intro hh
    obtain ⟨k,hk,h⟩ := obstacle_norm hh
    apply exists_idx
    exact ⟨k,hk,by simpa only [norm_smul,hn,mul_one,Real.norm_eq_abs] using h.symm⟩

/-- Every obstacle point, including every rim point, contains a spherical
subcap at each physical radius no greater than its own shell radius. -/
theorem physical_subcap {n : ℕ} {x : Vec (dimension n)}
    (hx : x∈obstacle (mesh n) (capChord n) (shellRadius n)) :
    ∃ R : ℝ, 1/2<R ∧ R<3/4 ∧ ∀ ρ : ℝ, 0<ρ → ρ≤R →
      ∃ y : Vec (dimension n), ‖y‖=R ∧ ‖y-x‖≤ρ/2 ∧
        ∀ z : Vec (dimension n), ‖z‖=R → ‖z-y‖≤(capChord n)^2*ρ/16 →
          z∈obstacle (mesh n) (capChord n) (shellRadius n) ∧ ‖z-x‖≤ρ := by
  obtain ⟨k,hk,θ,hθ,ha,rfl⟩ := hx
  let R := shellRadius n k
  have hb := radius_bounds hk
  have hR : 0<R := by dsimp [R];linarith [hb.1]
  refine ⟨R,hb.1,hb.2,?_⟩
  intro ρ hρ hρR
  have hch : 0<capChord n := by
    have hk : (0:ℝ) < scaleK n := by exact_mod_cast scaleK_pos n
    have hf : (0:ℝ) < frequency n (n-1) := by exact_mod_cast frequency_pos n (n-1)
    have hd : (0:ℝ) < dimension n := by exact_mod_cast dimension_pos n
    unfold capChord
    positivity
  obtain ⟨v,hv,hvθ,full⟩ := HallGeometry.local_subcap (center_norm hk) hθ hch
    (chord_le_one n) (div_pos hρ hR) ((div_le_one hR).mpr hρR) ha
  have scale (a b : Vec (dimension n)) : ‖R • a-R • b‖=R*‖a-b‖ := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  refine ⟨R • v,by simp [norm_smul,abs_of_pos hR,hv],?_,?_⟩
  · change ‖R • v-R • θ‖≤ρ/2
    rw [scale];field_simp at hvθ; nlinarith only [hvθ]
  intro z hz hzy
  let w := R⁻¹ • z
  have wnorm : ‖w‖=1 := by simp [w,norm_smul,hz,abs_of_pos hR,hR.ne']
  have zw : z=R • w := by simp [w,smul_smul,hR.ne']
  have hdist : ‖w-v‖≤(capChord n)^2*(ρ/R)/16 := by
    rw [zw,scale] at hzy
    field_simp; nlinarith only [hzy]
  obtain ⟨hw,hθ'⟩ := full w wnorm hdist
  refine ⟨⟨k,hk,w,wnorm,hw,zw⟩,?_⟩
  change ‖z-R • θ‖≤ρ
  rw [zw,scale]
  rw [mul_comm];exact (le_div_iff₀ hR).mp hθ'

end HallGrid
