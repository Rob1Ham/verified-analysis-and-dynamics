/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace DiffusionSampling

/-- The real dyadic step in the kth time grid. -/
def step (k:ℕ) : ℝ := ((2:ℝ)^k)⁻¹

theorem step_pos (k:ℕ) : 0<step k := by unfold step;positivity

def gridLevel {X:Type*} (mean:ℝ → X → ℝ) (a:ℝ) (k N:ℕ) : Set X :=
  {x | ∃ j:ℕ,0<j ∧ j≤N ∧ a<mean (j*step k) x}

theorem grid_nested {X:Type*} (mean:ℝ → X → ℝ) (a:ℝ) :
    Monotone (fun k => ⋃ N,gridLevel mean a k N) := by
  apply monotone_nat_of_le_succ
  intro k x
  simp only [mem_iUnion,gridLevel,mem_ofPred_eq]
  rintro ⟨N,j,hj,hN,ha⟩
  refine ⟨2*N,2*j,by omega,by omega,?_⟩
  convert ha using 2
  simp [step,pow_succ, mul_assoc, mul_comm]

theorem allTimes_eq_dyadic {X:Type*} (mean:ℝ → X → ℝ) (a:ℝ)
    (cont:∀x r,0<r → ContinuousAt (fun s => mean s x) r) :
    {x | ∃r:ℝ,0<r ∧ a<mean r x}=⋃ k,⋃ N,gridLevel mean a k N := by
  ext x
  simp only [mem_iUnion,gridLevel,mem_ofPred_eq]
  constructor
  · rintro ⟨r,hr,ha⟩
    let j (k:ℕ) := ⌊r*(2:ℝ)^k⌋₊
    have lim : Tendsto (fun k => (j k:ℝ)*step k) atTop (𝓝 r) := by
      simpa only [j,step,div_eq_mul_inv,Function.comp_def] using
        (tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num :(1:ℝ)<2))
    have limM := (cont x r hr).tendsto.comp lim
    have both := (lim.eventually (Ioi_mem_nhds hr)).and (limM.eventually (Ioi_mem_nhds ha))
    obtain ⟨k,hk,hm⟩ := both.exists
    refine ⟨k,j k,j k,?_,le_rfl,hm⟩
    by_contra! hh
    have : j k=0 := Nat.eq_zero_of_le_zero hh
    simp [this] at hk
  · rintro ⟨k,N,j,hj,_,ha⟩
    exact ⟨(j:ℝ)*step k,mul_pos (by exact_mod_cast hj) (step_pos k),ha⟩

/-- A common bound for all finite dyadic grids passes to the set where some
positive real time average exceeds a strict level. Countable monotone limits
enter twice: first in the number of steps, then in the mesh. -/
theorem allTimes_measure_le {X:Type*} [MeasurableSpace X] (μ:Measure X) (mean:ℝ → X → ℝ)
    (a:ℝ) (B:ℝ≥0∞) (cont:∀x r,0<r → ContinuousAt (fun s => mean s x) r)
    (finite:∀ k N,μ (gridLevel mean a k N)≤B) :
    μ {x | ∃r:ℝ,0<r ∧ a<mean r x}≤B := by
  rw [allTimes_eq_dyadic mean a cont,(grid_nested mean a).measure_iUnion]
  apply iSup_le
  intro k
  have h : Monotone (gridLevel mean a k) := by
    intro p q pq x
    rintro ⟨j,hj,hp,ha⟩
    exact ⟨j,hj,hp.trans pq,ha⟩
  rw [h.measure_iUnion]
  exact iSup_le (finite k)

end DiffusionSampling
