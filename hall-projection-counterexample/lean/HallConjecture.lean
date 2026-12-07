import GridExistence
import DirichletUniqueness
import PublishedPoisson
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory HallPoisson HallRim HallGrid HallTree
open scoped Topology
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

/-- Harmonic measure as the classical Dirichlet solution on the perforated ball (cf. Knopf 1986, p. 105). -/
def harmonicMeasure (n : ℕ) : Vec (dimension n) → ℝ := Classical.choose (grid_solution_exists n)

theorem harmonicMeasure_solution (n : ℕ) : gridSolution n (harmonicMeasure n) :=
  Classical.choose_spec (grid_solution_exists n)

theorem harmonicMeasure_unique (n : ℕ) {u : Vec (dimension n) → ℝ} (hu : gridSolution n u) :
    EqOn u (harmonicMeasure n) (closure (gridDomain n)) := grid_unique n u _ hu (harmonicMeasure_solution n)

def projectedDirections (n : ℕ) : Set (Dir (Vec (dimension n))) :=
  {θ | (θ : Vec (dimension n))∈NormedSpace.normalize '' gridObstacle n}

theorem projection_value_one (n : ℕ) : projectedValue (projectedDirections n) 0=1 := by
  have pos : 0<dimension n := dimension_pos n
  letI : Nonempty (Fin (dimension n)) := ⟨⟨0,pos⟩⟩
  have eq : projectedDirections n=univ := by
    apply eq_univ_of_forall
    intro θ
    change (θ : Vec (dimension n))∈NormedSpace.normalize '' gridObstacle n
    rw [constructed_full_projection]
    exact mem_sphere_zero_iff_norm.mp θ.2
  rw [eq];exact projected_full_sphere

theorem source_domain (n : ℕ) :
    2≤dimension n ∧ IsOpen (gridDomain n) ∧ (0 : Vec (dimension n))∈gridDomain n ∧
    gridObstacle n⊆{x | 1/2<‖x‖ ∧ ‖x‖<3/4} := by
  have dim : 1<dimension n := one_lt_dimension n
  have band : gridObstacle n⊆{x | 1/2<‖x‖ ∧ ‖x‖<3/4} := by
    rintro x ⟨k,hk,θ,unit,_,rfl⟩
    have limits := radius_bounds hk
    have pos : 0<shellRadius n k := by linarith [limits.1]
    simpa only [Set.mem_setOf_eq,norm_smul,Real.norm_eq_abs,abs_of_pos pos,unit,mul_one] using limits
  refine ⟨dim,isOpen_ball.sdiff (obstacle_isCompact ..).isClosed,⟨mem_ball_self (by norm_num),?_⟩,band⟩
  intro impossible
  have above := (band impossible).1
  have lower : (1:ℝ)/2<0 := by simpa only [norm_zero] using above
  linarith

/-- For each proposed absolute constant there is an actual regular connected Euclidean domain and
a fully projecting compact obstacle for which the Dirichlet solution violates that bound. -/
theorem hall_counterexample (hunion : ExtraDimensions.riccati = false) (c : ℝ) (cp : 0<c) :
    ∃ n≥1,2≤dimension n ∧ IsOpen (gridDomain n) ∧ (0 : Vec (dimension n))∈gridDomain n ∧
      gridObstacle n⊆{x | 1/2<‖x‖ ∧ ‖x‖<3/4} ∧ IsCompact (gridObstacle n) ∧ IsPathConnected (gridDomain n) ∧
      (∀ p,p∈gridObstacle n ∨ ‖p‖=1 → hasSourceBarrier (gridDomain n) p) ∧
      NormedSpace.normalize '' gridObstacle n={θ : Vec (dimension n) | ‖θ‖=1} ∧
      gridSolution n (harmonicMeasure n) ∧ projectedValue (projectedDirections n) 0=1 ∧
      harmonicMeasure n 0<c*projectedValue (projectedDirections n) 0 := by
  obtain ⟨n,hn,compact,connected,barrier,projection,small,_⟩ := below_every_constant hunion c cp
  obtain ⟨dim,op,origin,band⟩ := source_domain n
  refine ⟨n,hn,dim,op,origin,band,compact,connected,barrier,projection,harmonicMeasure_solution n,projection_value_one n,?_⟩
  simpa only [projection_value_one,mul_one] using small _ (harmonicMeasure_solution n)

theorem hall_constructed_rate (hunion : ExtraDimensions.riccati = false) (n : ℕ) (pos : 1≤n) :
    harmonicMeasure n 0≤HallCaps.treeSurvival n+1/(2:ℝ)^(n+2) ∧
    (dimension n<2^(40*(n+1)^2+162*(n+1)+26) →
      harmonicMeasure n 0≤5*Real.sqrt (40*Real.log 2)/Real.sqrt (Real.log (dimension n:ℝ))) :=
  solution_quantitative hunion n pos _ (harmonicMeasure_solution n)

end HallBrownian
