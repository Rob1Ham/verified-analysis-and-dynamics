/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HarmonicPolynomials
noncomputable section
open Set Metric InnerProductSpace MvPolynomial CapCoordinates
namespace SpherePolynomial
set_option maxHeartbeats 1200000

theorem lap_mul {n:ℕ} (p q:P n) : lap (p*q)=lap p*q + 2*(∑ i:Fin n,pderiv i p*pderiv i q)+p*lap q := by
  calc lap (p*q) = ∑ i:Fin n, ((pderiv i (pderiv i p)*q+2*(pderiv i p*pderiv i q))+p*pderiv i (pderiv i q)) := by
         unfold lap
         apply Finset.sum_congr rfl
         intro i _
         simp only [pderiv_mul,map_add];ring
       _ = _ := by simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,lap]

theorem lap_sub {n:ℕ} (p q:P n) : lap (p-q)=lap p-lap q := by simp [lap,Finset.sum_sub_distrib]

theorem lap_scale {n:ℕ} (c:ℝ) (p:P n) : lap (C c*p)=C c*lap p := by simp [lap,Finset.mul_sum]

theorem lap_partial {n:ℕ} (p:P n) (j:Fin n) : lap (pderiv j p)=pderiv j (lap p) := by
  simp only [lap,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_comm i j p,pderiv_comm i j (pderiv i p)]

theorem lap_coordinate_mul {n:ℕ} (p:P n) (j:Fin n) : lap (X j*p)=2*pderiv j p+X j*lap p := by
  have lx : lap (X j:P n)=0 := by
    unfold lap;apply Finset.sum_eq_zero;intro i _;by_cases e:j=i <;> simp [pderiv_X,e]
  have grad : (∑ i:Fin n,pderiv i (X j:P n)*pderiv i p)=pderiv j p := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro e _ ne;simp [pderiv_X_of_ne ne.symm]
    · simp
  rw [lap_mul,lx,grad];ring

theorem partial_radius {n:ℕ} (i:Fin n) : pderiv i (radiusSq n)=2*X i := by
  have step (j:Fin n) : pderiv i ((X j:P n)^2) = if j=i then 2*X i else 0 := by
    by_cases eq:j=i <;> simp [eq]
  simp [radiusSq,map_sum,step]

theorem lap_radius {n:ℕ} : lap (radiusSq n) = 2*(n:P n) := by
  have two (i:Fin n) : pderiv i (2:P n)=0 := by
    have e : (2:P n)=C (2:ℝ) := (map_ofNat C 2).symm
    rw [e,pderiv_C]
  simp only [lap,partial_radius,pderiv_mul,two,pderiv_X_self,one_mul,mul_zero,add_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem lap_radius_mul {n k:ℕ} {q:P n} (hom:q.IsHomogeneous k) (harm:lap q=0) :
    lap (radiusSq n*q) = C (2*((n:ℝ)+2*k))*q := by
  have e := hom.sum_X_mul_pderiv
  rw [nsmul_eq_mul] at e
  rw [lap_mul,lap_radius,harm,mul_zero,add_zero]
  simp_rw [partial_radius,mul_assoc,←Finset.mul_sum,e]
  norm_num [map_ofNat]
  ring

theorem homogeneous_radius (n:ℕ) : (radiusSq n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow (R:=ℝ) i 2)

theorem radius_on_sphere {n:ℕ} (x:SpherePoisson.S n) : value (radiusSq n) x=1 := by
  change (eval fun i => (x:E n) i) (∑ i:Fin n,(X i:P n)^2)=1
  simp only [map_sum,map_pow,eval_X,←EuclideanSpace.real_norm_sq_eq,ConeSurface.unit_norm,one_pow]

/-- Multiply a harmonic polynomial of degree j+1 by a coordinate. The
boundary product splits into harmonics of degrees j and j+2. -/
theorem coordinate_split {n j:ℕ} (hn:2≤n) {p:P n} (hom:p.IsHomogeneous (j+1)) (harm:lap p=0) (i:Fin n) :
    ∃ (lo hi:P n), lo.IsHomogeneous j ∧ lap lo=0 ∧ hi.IsHomogeneous (j+2) ∧ lap hi=0 ∧
      ∀x:SpherePoisson.S n, value (X i*p) x=value lo x+value hi x := by
  let d:ℝ := n+2*(j:ℝ)
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have dp : 0<d := by dsimp [d];positivity
  let q := pderiv i p
  have qh : q.IsHomogeneous j := by simpa [q] using hom.pderiv (i:=i)
  have ql : lap q=0 := by rw [show lap q=pderiv i (lap p) from lap_partial p i,harm,map_zero]
  let lo := C d⁻¹*q
  have loh : lo.IsHomogeneous j := qh.C_mul _
  have lol : lap lo=0 := by rw [show lap lo=C d⁻¹*lap q from lap_scale _ _,ql,mul_zero]
  let hi := X i*p-radiusSq n*lo
  have hih : hi.IsHomogeneous (j+2) := by
    apply IsHomogeneous.sub
    · simpa only [show 1+(j+1)=j+2 by omega] using (isHomogeneous_X ℝ i).mul hom
    · simpa only [Nat.add_comm 2 j] using (homogeneous_radius n).mul loh
  have hil : lap hi=0 := by
    rw [show lap hi=lap (X i*p)-lap (radiusSq n*lo) from lap_sub _ _,lap_coordinate_mul,harm,mul_zero,add_zero,
      lap_radius_mul loh lol]
    change 2*q-C (2*d)*(C d⁻¹*q)=0
    have cc : C (2*d)*C d⁻¹=(2:P n) := by
      rw [←map_mul,mul_assoc,mul_inv_cancel₀ dp.ne',mul_one]; exact map_ofNat C 2
    rw [←mul_assoc,cc,sub_self]
  refine ⟨lo,hi,loh,lol,hih,hil,fun x => ?_⟩
  have mulval (a b:P n) : value (a*b) x=value a x*value b x := map_mul _ _ _
  have subval (a b:P n) : value (a-b) x=value a x-value b x := map_sub _ _ _
  have hival : value hi x=value (X i*p) x-value lo x := by
    change value (X i*p-radiusSq n*lo) x=_
    rw [subval,mulval (radiusSq n) lo,radius_on_sphere x,one_mul]
  rw [hival];ring
end SpherePolynomial
