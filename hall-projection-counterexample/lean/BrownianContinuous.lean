import BrownianMaximal
import BrownianMoments
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Continuity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace HallBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem finite_maximal {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : Martingale X F P) (h2 : ∀ i, MemLp (X i) 2 P)
    (T : ℝ≥0) (s : Finset ℝ≥0) (hs : ∀ t∈s,t≤T) (u : ℝ≥0) :
    (u:ℝ≥0∞) * P {ω | ∃ t∈s, (u:ℝ) ≤ X t ω ^2} ≤ ENNReal.ofReal (∫ ω, X T ω ^2 ∂P) := by
  classical
  let A := insert T s
  have memT : T∈A := Finset.mem_insert_self ..
  have hp : 0<A.card := Finset.card_pos.mpr ⟨T,memT⟩
  let idx (n : ℕ) : Fin A.card := ⟨min n (A.card-1),by omega⟩
  let t (n : ℕ) := A.orderEmbOfFin rfl (idx n)
  have mono : Monotone t := fun i j h => (A.orderEmbOfFin rfl).monotone (by
    change min i (A.card-1) ≤ min j (A.card-1);exact min_le_min_right _ h)
  have last : t (A.card-1)=T := by
    have heq : idx (A.card-1)=⟨A.card-1,by omega⟩ := Fin.ext (min_self _)
    dsimp only [t]
    rw [heq,Finset.orderEmbOfFin_last rfl hp]
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rfl
      · exact hs j hj
    · exact Finset.le_max' _ _ memT
  have g := grid_maximal h h2 mono (A.card-1) u
  rw [last] at g
  refine le_trans ?_ g
  apply mul_le_mul_right _ _
  apply measure_mono
  rintro ω ⟨t₀,hm,hw⟩
  let j := (A.orderIsoOfFin rfl).symm ⟨t₀,Finset.mem_insert_of_mem hm⟩
  have hj : (j:ℕ)≤A.card-1 := by have := j.isLt;omega
  refine ⟨j,hj,?_⟩
  have hij : idx j=j := Fin.ext (min_eq_left hj)
  have hit : t j=t₀ := by
    dsimp only [t];rw [hij,←Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
  simpa only [hit] using hw

/-- A single terminal second moment controls the whole continuous-time
path, including every intermediate excursion. The event can be given its
outer measure even when paths are continuous only almost surely. -/
theorem continuous_maximal {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : Martingale X F P) (h2 : ∀ i, MemLp (X i) 2 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun i => X i ω) (T u : ℝ≥0) :
    (u:ℝ≥0∞) * P {ω | ∃ t≤T, (u:ℝ) < X t ω ^2} ≤ ENNReal.ofReal (∫ ω, X T ω ^2 ∂P) := by
  classical
  obtain ⟨e,he⟩ := TopologicalSpace.exists_dense_seq (Iic T)
  let s (n : ℕ) := (Finset.range n).image (fun i => (e i).val)
  let A (n : ℕ) : Set Ω := {ω | ∃ t∈s n, (u:ℝ) ≤ X t ω^2}
  have mono : Monotone A := by
    intro i j hij ω
    rintro ⟨t,ht,hw⟩
    exact ⟨t,Finset.image_mono _ (Finset.range_mono hij) ht,hw⟩
  have sub : {ω | ∃ t≤T, (u:ℝ)<X t ω ^2} ≤ᵐ[P] ⋃ n,A n := by
    filter_upwards [hc] with ω hω
    rintro ⟨t,ht,hgt⟩
    let U : Set (Iic T) := {r | (u:ℝ)<X r.val ω ^2}
    have hop : IsOpen U := isOpen_lt continuous_const ((hω.comp continuous_subtype_val).pow 2)
    have hit := (show Dense (range e) from he).inter_open_nonempty U hop ⟨⟨t,ht⟩,hgt⟩
    obtain ⟨z,hz,⟨j,rfl⟩⟩ := hit
    exact mem_iUnion.mpr ⟨j+1,⟨(e j).val,Finset.mem_image.mpr ⟨j,by simp,rfl⟩,hz.le⟩⟩
  calc
    _ ≤ (u:ℝ≥0∞) * P (⋃ n,A n) := mul_le_mul_right (measure_mono_ae sub) _
    _ = ⨆ n, (u:ℝ≥0∞) * P (A n) := by rw [mono.directed_le.measure_iUnion,ENNReal.mul_iSup]
    _ ≤ _ := by
      apply iSup_le;intro n
      apply finite_maximal h h2 T (s n) _ u
      rintro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact (e i).property

theorem brownian_maximal {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P)
    (hM : ∀ t, StronglyMeasurable (B t)) (T u : ℝ≥0) :
    (u:ℝ≥0∞) * P {ω | ∃ t≤T, (u:ℝ)<B t ω ^ 2} ≤ T := by
  have H := continuous_maximal (natural_martingale h hM)
    (fun t => (h.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two) h.cont T u
  simpa [brownian_second h T] using H

/-- For both sides of a node time one forward increment process suffices.
An oscillation of size a forces an excursion from the left endpoint of
size greater than a/2. The terminal time of that process is 2h. -/
theorem node_oscillation {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hM : ∀ t, StronglyMeasurable (B t)) (t h a : ℝ≥0) (hh : h≤t) :
    ((a^2/4 : ℝ≥0) : ℝ≥0∞) * P {ω | ∃ s : ℝ≥0, t-h≤s ∧ s≤t+h ∧
      (a:ℝ) < |B s ω-B t ω|} ≤ (2*h : ℝ≥0) := by
  let L := t-h
  let Y := fun s ω => B (L+s) ω-B L ω
  have H := brownian_maximal (hB.shift L) (fun s => (hM (L+s)).sub (hM L)) (2*h) (a^2/4)
  refine le_trans ?_ H
  apply mul_le_mul_right _ _
  apply measure_mono
  rintro ω ⟨s,hs,hs',ha⟩
  have bound (r : ℝ≥0) (rl : L≤r) (rt : r≤t+h) :
      r-L≤2*h := by
    apply (tsub_le_iff_right).2
    have hi : L+h=t := tsub_add_cancel_of_le hh
    calc r ≤ t+h := rt
         _ = 2*h+L := by rw [←hi];ring
  have tL : L≤t := tsub_le_self
  have hta : (a:ℝ)/2 < |B s ω-B L ω| ∨ (a:ℝ)/2 < |B t ω-B L ω| := by
    have tri := abs_sub_le (B s ω) (B L ω) (B t ω)
    rw [abs_sub_comm (B L ω)] at tri
    by_contra! no;linarith [no.1,no.2]
  have lift (r : ℝ≥0) (rl : L≤r) (rt : r≤t+h) (hr : (a:ℝ)/2 < |B r ω-B L ω|) :
      ∃ j≤2*h, ((a^2/4 : ℝ≥0):ℝ) < (B (L+j) ω - B L ω)^2 := by
    refine ⟨r-L,bound r rl rt,?_⟩
    rw [add_tsub_cancel_of_le rl]
    push_cast
    have hh' := sq_lt_sq' (by linarith [abs_nonneg (B r ω-B L ω),a.coe_nonneg] :
      -( |B r ω-B L ω| ) < (a:ℝ)/2) hr
    rw [sq_abs] at hh'
    nlinarith only [hh']
  exact hta.elim (lift s hs hs') (lift t tL (le_add_right le_rfl))

end HallBrownian
