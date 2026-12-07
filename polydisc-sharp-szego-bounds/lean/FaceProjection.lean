import FaceMixedMoments

noncomputable section
open Set MeasureTheory Filter Complex Function Metric Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity ProductCauchy
variable {n:ℕ}

def totalMass (k:J n) : ℝ := 2*Real.pi^n*(∑l,((k l:ℝ)+1))/(∏l,((k l:ℝ)+1))

theorem total_pos (hn:0<n) (k:J n) : 0<totalMass k := by
  rw [←show (∫z,‖monomial k z‖^2 ∂surface n)=totalMass k from squared_norm k]
  exact squared_positive hn k

theorem inner_mode (j k:J n) :
    ⟪mode j,mode k⟫_ℂ = if j=k then (totalMass k:ℂ) else 0 := by
  classical
  by_cases eq:j=k
  · subst j
    rw [ite_eq_left rfl,MeasureTheory.L2.inner_def]
    have rep:(fun z=>⟪mode k z,mode k z⟫_ℂ)=ᵐ[surface n] (fun z=>((‖monomial k z‖^2:ℝ):ℂ)):=by
      filter_upwards [mode_ae k] with z hz;rw [hz]
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl
    rw [integral_congr_ae rep,integral_complex_ofReal,squared_norm];rfl
  · rw [ite_eq_right eq];exact modes_orthogonal eq

theorem hardy_characterizes (f g:L2 n) (mem:g∈SzegoSection.hardy n)
    (agree:∀j:J n,⟪mode j,f⟫_ℂ=⟪mode j,g⟫_ℂ) :
    (SzegoSection.hardy n).starProjection f=g := by
  apply Submodule.eq_starProjection_of_mem_orthogonal mem
  rw [SzegoSection.hardy,Submodule.orthogonal_closure]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j,rfl⟩:=hw
    rw [inner_sub_right,agree,sub_self]
  | zero => rw [inner_zero_left]
  | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
  | smul c u _ hu => rw [inner_smul_left,hu,mul_zero]

def faceCoefficient (i:Fin n) (a k:J n) : ℂ := (faceMass i a:ℂ)/(totalMass k:ℂ)

theorem projected_face_mode (i:Fin n) (a b:J n) :
    (SzegoSection.hardy n).starProjection (faceInput 2 i a b)=
      if b≤a then faceCoefficient i a (a-b) • mode (a-b) else 0 := by
  classical
  by_cases le:b≤a
  · rw [ite_eq_left le]
    apply hardy_characterizes
    · exact (SzegoSection.hardy n).smul_mem _ (SzegoSection.trace_mem (mode_isTrace _))
    intro j
    rw [mode_pairing,inner_smul_right,inner_mode]
    by_cases eq:j=a-b
    · have sel:a=b+j := by
        rw [eq]
        funext l
        exact (Nat.add_sub_of_le (show b l≤a l from le l)).symm
      rw [ite_eq_left sel,ite_eq_left eq,faceCoefficient,div_mul_cancel₀]
      exact Complex.ofReal_ne_zero.mpr (total_pos (Nat.zero_lt_of_lt i.isLt) (a-b)).ne'
    · have no:a≠b+j:=by
        intro sel
        apply eq
        funext l
        have :=congrFun sel l
        change a l=b l+j l at this
        change j l=a l-b l
        omega
      rw [ite_eq_right no,ite_eq_right eq,mul_zero]
  · rw [ite_eq_right le]
    apply hardy_characterizes _ _ (Submodule.zero_mem _)
    intro k
    have no:a≠b+k:=by
      intro eq;apply le;intro l;rw [eq];exact Nat.le_add_right _ _
    rw [mode_pairing,ite_eq_right no,inner_zero_right]

end PolydiscSurface
