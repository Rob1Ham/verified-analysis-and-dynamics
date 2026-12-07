import PairFaceChart
import PhysicalProduct
import FactorModes

noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open CauchyLp PolydiscMoments PolydiscProduct PolydiscBergman

local instance (d:ℕ) : IsFiniteMeasure (remainingDisks d) := by unfold remainingDisks;infer_instance
variable {d:ℕ}{I:Type*}
def rawProduct (s:Finset I) (c:I→ℂ) (D:Fin (d+1)→I→ℂ→ℂ) (U:I→BidiscPoint→ℂ) (xy:M d) : ℂ :=
  ∑i∈s,(c i*∏l,D l i (xy.1 l))*U i xy.2

theorem product_representative {P:ℝ≥0∞} (s:Finset I) (c:I→ℂ)
    (f:Fin (d+1)→I→DiskLp P) (u:I→SurfaceLp P)
    (D:Fin (d+1)→I→ℂ→ℂ)(U:I→BidiscPoint→ℂ)
    (hf:∀l i,(f l i:ℂ→ℂ)=ᵐ[disk] D l i)(hu:∀i,(u i:BidiscPoint→ℂ)=ᵐ[surface 2] U i) :
    productData s c f u=ᵐ[productMeasure d] rawProduct s c D U := by
  have fgood (i:I)(l:Fin (d+1)):∀ᵐ xy∂productMeasure d, f l i (xy.1 l)=D l i (xy.1 l) :=
    ((Measure.quasiMeasurePreserving_eval (fun _:Fin (d+1)=>disk) l).comp
      (Measure.quasiMeasurePreserving_fst (μ:=remainingDisks (d+1)) (ν:=surface 2))).ae_eq_comp (hf l i)
  have ugood(i:I):∀ᵐ xy∂productMeasure d,u i xy.2=U i xy.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=remainingDisks (d+1)) (ν:=surface 2)).ae_eq_comp (hu i)
  have good(i:I):∀ᵐ xy∂productMeasure d,(∀l,f l i (xy.1 l)=D l i (xy.1 l)) ∧ u i xy.2=U i xy.2 :=
    (eventually_all.mpr (fgood i)).and (ugood i)
  filter_upwards [s.eventually_all.mpr (fun i _=>good i)] with xy h
  unfold productData tensorSum discAmplitude rawProduct
  apply Finset.sum_congr rfl
  intro i hi
  simp only [(h i hi).1,(h i hi).2]

def inputProduct (s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)) :=
  rawProduct s c (fun l i=>BidiscOrthogonality.mixed (A i l) (B i l)) (fun i=>faceData h (a i) (b i))

def outputProduct (s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)) :=
  rawProduct s c (fun l i z=>diskAmplitude (A i l) (B i l)*z^(A i l-B i l))
    (fun i z=>faceAmplitude h (a i) (b i)*monomial (a i-b i) z)

theorem mixed_product_bound {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)] (s:Finset I) (c:I→ℂ)
    (h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)) :
    eLpNorm (outputProduct s c h a b A B) (ENNReal.ofReal p) (productMeasure d) ≤
      (ENNReal.ofReal (16384*(max p (p/(p-1)))^2)*(ENNReal.ofReal (4*(p+p/(p-1))))^(d+1))*
        eLpNorm (inputProduct s c h a b A B) (ENNReal.ofReal p) (productMeasure d) := by
  let P:=ENNReal.ofReal p
  let f(l:Fin (d+1))(i:I):=diskInput P (A i l) (B i l)
  let u(i:I):=faceInput P h (a i) (b i)
  have input:productData s c f u=ᵐ[productMeasure d] inputProduct s c h a b A B :=
    product_representative s c f u _ _ (fun l i=>(mixed_mem P _ _).coeFn_toLp) (fun i=>(data_mem P h _ _).coeFn_toLp)
  have output:productData s c (fun l i=>diskOperator p hp (f l i)) (fun i=>boundedSzego p hp (u i))=ᵐ[productMeasure d] outputProduct s c h a b A B :=
    product_representative s c _ _ _ _ (fun l i=>actual_disc_modes hp _ _) (fun i=>actual_bidisc_modes hp h _ _)
  rw [←eLpNorm_congr_ae input,←eLpNorm_congr_ae output]
  exact physical_product_bound hp s c f u
end PolydiscSurface
