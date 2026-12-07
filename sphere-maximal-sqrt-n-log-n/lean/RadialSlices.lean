/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import CapCoordinates

noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped ENNReal
namespace RadialSlices
set_option maxHeartbeats 1000000
open CapCoordinates SphericalCapBounds

/-- The one-dimensional polar Jacobian of the transverse Euclidean section. -/
theorem integrate_norm {n:ℕ} (hn:0<n) (G:ℝ→ℝ) :
    (∫ v:E n,G ‖v‖) = unitSphereArea n * ∫ r in Ioi (0:ℝ),r^(n-1)*G r := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have factor := (volume : Measure (E n)).toSphere_real_apply_univ
  rw [ConeSurface.total hn,finrank_euclideanSpace,Fintype.card_fin] at factor
  rw [integral_fun_norm_addHaar (volume : Measure (E n)),finrank_euclideanSpace,Fintype.card_fin]
  simp only [nsmul_eq_mul,smul_eq_mul]
  rw [←mul_assoc,←factor]

def region {n:ℕ} (c:ℝ) : Set (ℝ × E n) := {p | planar c p.1 ‖p.2‖}
def cut (c s r:ℝ) : ℝ := by classical exact if planar c s r then 1 else 0
def P (c:ℝ) : Set (ℝ × ℝ) := {p | 0<p.2 ∧ planar c p.1 p.2}

theorem region_open (n:ℕ) (c:ℝ) : IsOpen (region (n:=n) c) := by
  let L : ℝ × E n → ℝ := fun p ↦ p.1^2+‖p.2‖^2
  have h : Continuous L := by fun_prop
  change IsOpen ({p : ℝ × E n | (0:ℝ)<L p} ∩ ({p | L p<1} ∩ {p | c*Real.sqrt (L p)<p.1}))
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) h).inter ((isOpen_lt h (continuous_const (y:=(1:ℝ)))).inter
    (isOpen_lt ((continuous_const (y:=c)).mul h.sqrt) continuous_fst))

theorem planar_open (c:ℝ) : IsOpen (P c) := by
  let L : ℝ × ℝ → ℝ := fun p ↦ p.1^2+p.2^2
  have h : Continuous L := by fun_prop
  change IsOpen ({p : ℝ × ℝ | (0:ℝ)<p.2} ∩ ({p | 0<L p} ∩ ({p | L p<1} ∩ {p | c*Real.sqrt (L p)<p.1})))
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_snd).inter
    ((isOpen_lt (continuous_const (y:=(0:ℝ))) h).inter ((isOpen_lt h (continuous_const (y:=(1:ℝ)))).inter
      (isOpen_lt ((continuous_const (y:=c)).mul h.sqrt) continuous_fst)))

theorem bounded_region (n:ℕ) (c:ℝ) : region (n:=n) c ⊆ closedBall 0 1 := by
  intro p hp
  obtain ⟨_,sum,_⟩ := hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by nlinarith [sq_nonneg (‖p.2‖),sq_nonneg (p.1+1)],by nlinarith [sq_nonneg ‖p.2‖,sq_nonneg (p.1-1)]⟩,
    by nlinarith [sq_nonneg p.1,sq_nonneg (‖p.2‖-1)]⟩

theorem bounded_planar (c:ℝ) : P c ⊆ closedBall 0 1 := by
  intro p hp
  obtain ⟨rpos,_,sum,_⟩ := hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_of_nonneg rpos.le]
  exact ⟨⟨by nlinarith [sq_nonneg p.2,sq_nonneg (p.1+1)],by nlinarith [sq_nonneg p.2,sq_nonneg (p.1-1)]⟩,
    by nlinarith [sq_nonneg p.1,sq_nonneg (p.2-1)]⟩

theorem volume_to_plane {n:ℕ} (hn:0<n) (c:ℝ) :
    (volume:Measure (ℝ × E n)).real (region c) =
      unitSphereArea n * ∫ p in P c,p.2^(n-1) := by
  classical
  let S := region (n:=n) c
  let H : ℝ × E n → ℝ := S.indicator (fun _ ↦ 1)
  have meas := (region_open n c).measurableSet
  have int : Integrable H (volume.prod volume) := by
    apply (integrable_indicator_iff meas).mpr
    exact integrableOn_const ((measure_mono (bounded_region n c)).trans_lt measure_closedBall_lt_top).ne
  have eH (s:ℝ) (v:E n) : H (s,v)=cut c s ‖v‖ := by
    by_cases h:planar c s ‖v‖ <;> simp [H,S,region,cut,h]
  let V : ℝ × ℝ → ℝ := (P c).indicator (fun p ↦ p.2^(n-1))
  have Vint : Integrable V (volume.prod volume) := by
    apply (integrable_indicator_iff (planar_open c).measurableSet).mpr
    have continuous_weight : Continuous (fun p : ℝ × ℝ=>p.2^(n-1)) := by fun_prop
    have full : IntegrableOn (fun p : ℝ × ℝ=>p.2^(n-1)) (closedBall 0 1) (volume.prod volume) :=
      continuous_weight.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact full.mono_set (bounded_planar c)
  have slice (s:ℝ) : (∫ v:E n,H (s,v))=unitSphereArea n * ∫ r:ℝ,V (s,r) := by
    simp_rw [eH];rw [integrate_norm hn]
    congr 1
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae;apply Eventually.of_forall
    intro r
    by_cases hp:0<r <;> by_cases test:planar c s r <;> simp [V,P,cut,hp,test]
  rw [←setIntegral_one_eq_measureReal,←integral_indicator meas]
  change (∫ p,H p ∂volume.prod volume) = _
  rw [integral_prod H int]
  simp_rw [slice]
  rw [integral_const_mul,←integral_prod V Vint,integral_indicator (planar_open c).measurableSet]
  rfl

end RadialSlices
