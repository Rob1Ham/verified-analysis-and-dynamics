import GaussianTranslation
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace HallBrownian

def evenPhase : Set ℝ := {x | Even ⌊x⌋}
theorem evenPhase_measurable : MeasurableSet evenPhase := by
  exact Int.measurable_floor (MeasurableSet.of_discrete (s:={n : ℤ | Even n}))

/-- A one-unit translation interchanges the two floor parities. -/
theorem gaussian_parity {m : ℝ} {v : ℝ≥0} (hv : 0<v) :
    |(gaussianReal m v).real evenPhase-1/2| ≤ (Real.sqrt (2*π*v))⁻¹ /2 := by
  let P := gaussianReal m v
  have e : (fun x : ℝ => x+1) ⁻¹' evenPhase=evenPhaseᶜ := by
    ext x;change Even ⌊x+1⌋ ↔ ¬Even ⌊x⌋
    rw [Int.floor_add_one,Int.even_add_one]
  have flip : (gaussianReal (m+1) v).real evenPhase=P.real evenPhaseᶜ := by
    rw [←gaussianReal_map_add_const (μ:=m) (v:=v) 1,map_measureReal_apply (by fun_prop) evenPhase_measurable,e]
  have h := gaussian_translation (m:=m) hv (r:=1) (by norm_num) evenPhase_measurable
  have mass := measureReal_add_measureReal_compl (μ:=P) evenPhase_measurable
  simp only [one_mul,flip] at h
  rw [probReal_univ] at mass
  change |P.real evenPhase-P.real evenPhaseᶜ|≤_ at h
  rcases abs_le.mp h with ⟨lo,hi⟩
  apply abs_le.mpr;constructor <;> dsimp only [P] at * <;> linarith

def nearLattice (ε : ℝ) : Set ℝ := {x | ∃ z : ℤ, |x-(z:ℝ)|≤ε}

theorem nearLattice_measurable (ε : ℝ) : MeasurableSet (nearLattice ε) := by
  have e : nearLattice ε=⋃ z : ℤ,{x : ℝ | |x-z|≤ε} := by ext;simp [nearLattice]
  rw [e];apply MeasurableSet.iUnion;intro z
  exact measurableSet_le (by fun_prop) measurable_const

/-- Packing N translates, a distance 1/N apart, controls proximity to
any integer without summing tails of the Gaussian density. -/
theorem gaussian_near_lattice {m ε : ℝ} {v : ℝ≥0} (hv : 0<v) {N : ℕ} (hN : 0<N)
    (hε : 2*ε*(N:ℝ)<1) :
    (gaussianReal m v).real (nearLattice ε) ≤ 1/(N:ℝ)+(Real.sqrt (2*π*v))⁻¹ := by
  classical
  let P := gaussianReal m v
  let C := (Real.sqrt (2*π*v))⁻¹
  have hC : 0≤C := by dsimp [C];positivity
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  let r (i : Fin N) : ℝ := (i.val:ℝ)/N
  let S (i : Fin N) := (fun x : ℝ => x+r i) ⁻¹' nearLattice ε
  have meas (i) : MeasurableSet (S i) := (nearLattice_measurable ε).preimage (by fun_prop)
  have lo (i : Fin N) : P.real (nearLattice ε)-C≤P.real (S i) := by
    have eq : P.real (S i)=(gaussianReal (m+r i) v).real (nearLattice ε) := by
      rw [←gaussianReal_map_add_const (μ:=m) (v:=v) (r i),
        map_measureReal_apply (by fun_prop) (nearLattice_measurable ε)]
    have hr : 0≤r i := by dsimp [r];positivity
    have h1 : r i≤1 := (div_le_one hn).2 (by exact_mod_cast i.isLt.le)
    have h := (abs_le.mp (gaussian_translation (m:=m) hv hr (nearLattice_measurable ε))).2
    rw [eq];change (gaussianReal m v).real _-C≤_
    linarith [mul_le_mul_of_nonneg_right h1 hC]
  have disjoint (i j : Fin N) (hne : i≠j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha⟩ ⟨b,hb⟩
    change |x+(i.val:ℝ)/N-(a:ℝ)|≤ε at ha
    change |x+(j.val:ℝ)/N-(b:ℝ)|≤ε at hb
    let z : ℤ := (i.val:ℤ)-j.val-(N:ℤ)*(a-b)
    have hz : |(z:ℝ)|<1 := by
      have tri := abs_sub_le (x+(i.val:ℝ)/N-(a:ℝ)) 0 (x+(j.val:ℝ)/N-(b:ℝ))
      rw [sub_zero,zero_sub,abs_neg] at tri
      have id : (z:ℝ)=((x+(i.val:ℝ)/N-(a:ℝ))-(x+(j.val:ℝ)/N-(b:ℝ)))*N := by
        dsimp [z];push_cast;field_simp;ring
      rw [id,abs_mul,abs_of_pos hn];nlinarith [mul_le_mul_of_nonneg_right (tri.trans (add_le_add ha hb)) hn.le]
    have zi : |z|<1 := by exact_mod_cast hz
    have zz : z=0 := by rw [abs_lt] at zi;omega
    have bound : -(N:ℤ)<(i.val:ℤ)-j.val ∧ (i.val:ℤ)-j.val<N := by
      have := i.isLt;have := j.isLt;omega
    have ab : a=b := by
      dsimp only [z] at zz
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · have h' : a-b≤ -1 := by omega
        nlinarith [mul_le_mul_of_nonneg_left h' (show (0:ℤ)≤N by positivity)]
      · have h' : 1≤a-b := by omega
        nlinarith [mul_le_mul_of_nonneg_left h' (show (0:ℤ)≤N by positivity)]
    apply hne;apply Fin.ext; dsimp only [z] at zz;rw [ab,sub_self,mul_zero] at zz;omega
  have sum := sum_measureReal_le_measureReal_univ (μ:=P) (s:=Finset.univ)
    (fun i _ => meas i) (fun i _ j _ ne => disjoint i j ne)
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin N) _ => lo i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  rw [probReal_univ] at sum
  have bound : P.real (nearLattice ε)-C≤1/(N:ℝ) := by
    apply (le_div_iff₀ hn).mpr
    nlinarith only [s.trans sum]
  change P.real (nearLattice ε) ≤ 1/(N:ℝ)+C
  linarith only [bound]

end HallBrownian
