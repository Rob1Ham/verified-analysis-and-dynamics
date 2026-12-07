import RatioIntervals
noncomputable section
open Set MeasureTheory Filter Complex
open scoped ENNReal Topology
namespace PolydiscAngular
open CauchyLp PositiveBidisc

theorem ratio_norm {ι : Type*} {n : ℕ} {p : ℝ} (hp : 1<p) [Fact (1≤ENNReal.ofReal p)]
    (s : Finset ι) (j : ι → Axes n → ℕ) (a : ι → ℂ) :
    ‖torusClass (ENNReal.ofReal p) (polynomial s (fun i k => (j i k:ℤ)) (fun i => (ratio (j i):ℂ)*a i))‖ ≤
      (32*exponentLoss p)*‖torusClass (ENNReal.ofReal p) (polynomial s (fun i k => (j i k:ℤ)) a)‖ := by
  classical
  obtain ⟨D,dp,count⟩ := ratio_as_average s j
  let J (i : ι) (k : Axes n) : ℤ := j i k
  let F := polynomial s J a
  let G := polynomial s J (fun i => (ratio (j i):ℂ)*a i)
  let select (q : ℕ) (i : ι) := 0 ≤ index (offset n D (q+1)) (slope D (q+1)) (J i)
  let U (q : ℕ) := polynomial s J (fun i => if select q i then a i else 0)
  let C := 32*exponentLoss p
  let L := torusClass (d:=Axes n) (ENNReal.ofReal p)
  have identity : (D:ℂ) • G = ∑ q∈Finset.range D, U q := by
    ext x
    simp only [G,U,polynomial,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have cnt : (∑ q∈Finset.range D, if select q i then (1:ℂ) else 0)=(D:ℂ)*(ratio (j i):ℂ) := by
      have eq := congrArg (fun r : ℝ => (r:ℂ)) (count i hi)
      push_cast at eq
      simpa only [select,J,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using eq
    calc
      _ = ((D:ℂ)*(ratio (j i):ℂ))*(a i*monomial (J i) x) := by ring
      _ = _ := by
        rw [←cnt,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        by_cases h : select q i <;> simp [h]
  have single (q : ℕ) : ‖L (U q)‖≤C*‖L F‖ :=
    halfspace_norm hp s J a (offset n D (q+1)) (slope D (q+1))
  have bound : (D:ℝ)*‖L G‖ ≤ (D:ℝ)*(C*‖L F‖) := by
    calc
      _ = ‖L ((D:ℂ) • G)‖ := by rw [map_smul,norm_smul,Complex.norm_natCast]
      _ = ‖∑ q∈Finset.range D, L (U q)‖ := by rw [identity,map_sum]
      _ ≤ ∑ q∈Finset.range D, ‖L (U q)‖ := norm_sum_le _ _
      _ ≤ ∑ _q∈Finset.range D, C*‖L F‖ := Finset.sum_le_sum (fun q _ => single q)
      _ = _ := by simp [nsmul_eq_mul]
  exact (le_of_mul_le_mul_left bound (show (0:ℝ)<D by exact_mod_cast dp))

end PolydiscAngular
