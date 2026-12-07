import DirichletValue
import SourceBarrier
import ObstacleDomain
noncomputable section
open Real MeasureTheory ProbabilityTheory InnerProductSpace Set Filter HallGrid HallExit Metric HallTree NormedSpace
open HallCaps
open scoped Topology Laplacian NNReal
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

/-- A connected open perforated ball satisfying the entire barrier hypothesis,
and a fully projecting compact cap system for which no continuous harmonic
solution with the perforated-ball boundary data can realize the proposed lower bound. -/
theorem below_every_constant (hunion : ExtraDimensions.riccati = false) (c : ℝ) (cp : 0<c) :
    ∃ n≥1,IsCompact (gridObstacle n) ∧ IsPathConnected (gridDomain n) ∧
      (∀ p,p∈gridObstacle n ∨ ‖p‖=1 → HallRim.hasSourceBarrier (gridDomain n) p) ∧
      NormedSpace.normalize '' gridObstacle n={θ : Vec (dimension n) | ‖θ‖=1} ∧
      (∀ u : Vec (dimension n) → ℝ,gridSolution n u → u 0<c) ∧
      ¬∃ u : Vec (dimension n) → ℝ,gridSolution n u ∧ c≤u 0 := by
  obtain ⟨n,hn,full,hit⟩ := wiener_small_full_projection hunion c cp
  have bound (u : Vec (dimension n) → ℝ) (sol : gridSolution n u) : u 0<c :=
    (dirichlet_value n u sol).trans_lt hit
  exact ⟨n,hn,obstacle_isCompact ..,punctured_ball_pathConnected n,original_barrier_hypothesis n,full,bound,
    fun ⟨u,sol,above⟩ => (bound u sol).not_ge above⟩

theorem solution_quantitative (hunion : ExtraDimensions.riccati = false) (n : ℕ) (pos : 1≤n)
    (u : Vec (dimension n) → ℝ) (sol : gridSolution n u) :
    u 0≤treeSurvival n+1/(2:ℝ)^(n+2) ∧
    (dimension n<2^(40*(n+1)^2+162*(n+1)+26) →
      u 0≤5*Real.sqrt (40*Real.log 2)/Real.sqrt (Real.log (dimension n:ℝ))) := by
  rw [dirichlet_value n u sol]
  exact ⟨killed_ball_hit hunion n pos,wiener_log_bound hunion n pos⟩

end HallBrownian
