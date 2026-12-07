/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import AngularHeat
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real MvPolynomial
open scoped Topology Laplacian
open CapCoordinates
namespace SpherePolynomial
abbrev P (n:ℕ) := MvPolynomial (Fin n) ℝ

def value {n:ℕ} (p:P n) (x:E n) := eval (fun i => x i) p

def lap {n:ℕ} (p:P n) := ∑ i:Fin n, pderiv i (pderiv i p)

def radiusSq (n:ℕ) : P n := ∑ i:Fin n, X i^2

theorem smooth_value {n:ℕ} (p:P n) : ContDiff ℝ ⊤ (value p) := by
  induction p using MvPolynomial.induction_on with
  | C a => change ContDiff ℝ ⊤ (fun z:E n => value (C a) z); simpa [value] using (contDiff_const : ContDiff ℝ ⊤ (fun _:E n => a))
  | add p q hp hq => change ContDiff ℝ ⊤ (fun z:E n => value (p+q) z); simpa [value,Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have c : ContDiff ℝ ⊤ (fun z:E n => z i) := (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff
    change ContDiff ℝ ⊤ (fun z:E n => value (p*X i) z)
    simpa [value,Pi.mul_def] using hp.mul c

/-- Along a coordinate line the actual derivative is evaluation of the
formal partial derivative of the multivariate polynomial. -/
theorem line_partial {n:ℕ} (p:P n) (i:Fin n) (x:E n) : ∀ t:ℝ,
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    HasDerivAt (fun s:ℝ => value p (x+s • b i)) (value (pderiv i p) (x+t • b i)) t := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have coord (j:Fin n) (t:ℝ) : HasDerivAt (fun u:ℝ => value (X j) (x+u • b i))
      (value (pderiv i (X j)) (x+t • b i)) t := by
    by_cases eq : j=i
    · subst j
      simpa [value,b,EuclideanSpace.single] using (hasDerivAt_id t).const_add (x i)
    · simpa [value,b,EuclideanSpace.single,Pi.single_apply,eq,Ne.symm eq] using hasDerivAt_const t (x j)
  induction p using MvPolynomial.induction_on with
  | C a => intro t;simpa [value,pderiv_C] using hasDerivAt_const t a
  | add p q hp hq => intro t;simpa [value,Pi.add_def] using (hp t).add (hq t)
  | mul_X p j hp => intro t;simpa [value,b,pderiv_mul,Pi.mul_def,add_comm,mul_comm] using (hp t).mul (coord j t)

/-- Formal polynomial Laplacian equals the Euclidean Fréchet Hessian trace. -/
theorem laplacian_value {n:ℕ} (p:P n) (x:E n) : Δ (value p) x = value (lap p) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have smooth : ContDiffAt ℝ 2 (value p) x := ((smooth_value p).of_le (by norm_num)).contDiffAt
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i:Fin n,iteratedFDeriv ℝ 2 (value p) x ![b i,b i])=eval (fun i => x i) (∑ i:Fin n, pderiv i (pderiv i p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : deriv (fun u:ℝ => value p (x+u • b i))=(fun u => value (pderiv i p) (x+u • b i)) := funext fun u => (line_partial p i x u).deriv
  rw [←HallRim.line_second smooth,eq,(line_partial (pderiv i p) i x 0).deriv]
  simp [value]

theorem harmonic_value {n:ℕ} (p:P n) (hp:lap p=0) : HarmonicOnNhd (value p) univ := by
  intro x _
  refine ⟨((smooth_value p).of_le (by norm_num)).contDiffAt,?_⟩
  filter_upwards with z
  simp [laplacian_value,hp,value]

theorem homogeneous_value {n k:ℕ} {p:P n} (hp:p.IsHomogeneous k) (r:ℝ) (x:E n) :
    value p (r • x)=r^k*value p x := hp.eval_smul r (fun i => x i)

end SpherePolynomial
