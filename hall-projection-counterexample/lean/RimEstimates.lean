import Mathlib.Tactic
noncomputable section
open Real
namespace HallRim

/-- The contraction of the two first derivatives is uniformly elliptic
when the physical Gram matrix differs entrywise from the identity by e. -/
theorem gram_coercive (u v X C T e : ℝ) (hX : |X-1|≤e) (hC : |C|≤e)
    (hT : |T-1|≤e) (small : e≤1/4) :
    (u^2+v^2)/2 ≤ u^2*X-2*u*v*C+v^2*T := by
  have a := mul_le_mul_of_nonneg_right (abs_le.mp hX).1 (sq_nonneg u)
  have b := mul_le_mul_of_nonneg_right (abs_le.mp hT).1 (sq_nonneg v)
  have cross : 2*u*v*C≤e*(u^2+v^2) := by
    calc _ ≤ |2*u*v*C| := le_abs_self _
         _ = (2* |u| * |v|)* |C| := by simp [abs_mul]
         _ ≤ (2* |u| * |v|)*e := mul_le_mul_of_nonneg_left hC (by positivity)
         _ ≤ _ := by
            have bound : 2* |u| * |v|≤u^2+v^2 := by
              nlinarith only [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
            simpa only [mul_comm e] using mul_le_mul_of_nonneg_right bound ((abs_nonneg _).trans hC)
  have c := mul_le_mul_of_nonneg_right small (add_nonneg (sq_nonneg u) (sq_nonneg v))
  nlinarith only [a,b,c,cross]

/-- The cancellation between the two pure complex second derivatives leaves
a trace proportional to the departure from the Euclidean Gram matrix. -/
theorem conformal_trace_bound (A B u v X C T ls lt e U V : ℝ)
    (hX : |X-1|≤e) (hC : |C|≤e) (hT : |T-1|≤e)
    (hA : |A|≤U) (hB : |B|≤U) (hu : |u|≤V) (hv : |v|≤V) :
    |A*(X-T)-2*B*C+u*ls-v*lt| ≤ 4*U*e+V*(|ls| + |lt|) := by
  have ep := (abs_nonneg C).trans hC
  have up := (abs_nonneg A).trans hA
  have xt : |X-T|≤2*e := by
    calc _ = |(X-1)-(T-1)| := by ring_nf
         _ ≤ |X-1| + |T-1| := abs_sub _ _
         _ ≤ _ := by linarith
  calc _ ≤ |A*(X-T)-2*B*C+u*ls| + |v*lt| := abs_sub _ _
       _ ≤ |A*(X-T)-2*B*C| + |u*ls| + |v*lt| := by gcongr;exact abs_add_le _ _
       _ ≤ |A*(X-T)| + |2*B*C| + |u*ls| + |v*lt| := by gcongr;exact abs_sub _ _
       _ = |A| * |X-T| + 2* |B| * |C| + |u| * |ls| + |v| * |lt| := by simp [abs_mul]
       _ ≤ U*(2*e)+2*U*e+V* |ls| + V* |lt| := by gcongr
       _ = _ := by ring

/-- The singular negative squared-gradient term dominates both the
curvature error and the Laplacian of the strict quadratic barrier. Here
r is the fourth root of the distance to the cut in the two normal coordinates. -/
theorem strict_root_trace {f L G A d r : ℝ} (fr : 0<f) (r1 : r≤1) (f1 : f≤r)
    (d0 : 0≤d) (Lbound : r^4*L≤A*r)
    (Gbound : r^2/32≤r^8*G) (smallA : A*r^4≤1/256)
    (smallD : 8*d*r^6≤1/256) :
    2*f*L-G+8*d*(f*Real.sqrt f)<0 := by
  have rp := fr.trans_le f1
  have fm : f*Real.sqrt f≤1 := by
    have s : Real.sqrt f≤1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    simpa using mul_le_mul (f1.trans r1) s (Real.sqrt_nonneg _) zero_le_one
  have dterm : r^8*(8*d*(f*Real.sqrt f)) ≤ r^2/256 := by
    calc _ ≤ r^8*(8*d*1) := by gcongr
         _ = r^2*(8*d*r^6) := by ring
         _ ≤ r^2*(1/256) := mul_le_mul_of_nonneg_left smallD (sq_nonneg _)
         _ = _ := by ring
  have lterm : r^8*(2*f*L)≤r^2/128 := by
    calc _ = (2*f*r^4)*(r^4*L) := by ring
         _ ≤ (2*f*r^4)*(A*r) := mul_le_mul_of_nonneg_left Lbound (by positivity)
         _ = (2*f*r)*(A*r^4) := by ring
         _ ≤ (2*f*r)*(1/256) := mul_le_mul_of_nonneg_left smallA (by positivity)
         _ ≤ (2*r*r)*(1/256) := by gcongr
         _ = _ := by ring
  have neg : r^8*(2*f*L-G+8*d*(f*Real.sqrt f))<0 := by
    nlinarith only [lterm,dterm,Gbound,sq_pos_of_pos rp]
  exact neg_of_mul_neg_right neg (by positivity)

end HallRim
