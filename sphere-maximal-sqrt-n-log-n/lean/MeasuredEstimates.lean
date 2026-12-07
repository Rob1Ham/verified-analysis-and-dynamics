/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import AngularIntegral
import CapRanges

noncomputable section
open Set MeasureTheory Metric Real
namespace MeasuredEstimates
open CapCoordinates ConeSurface AngularIntegral SphericalCapBounds

theorem chordal_cap {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) {t:ℝ} (ht:0≤t) (h2:t≤2) :
    (volume : Measure (E n)).toSphere.real (cap x t)=sphericalCapMeasure n t := by
  rcases ht.eq_or_lt with z|p
  · subst t
    have emp : cap x 0=∅ := by
      ext y
      simp [cap]
    simp [emp,sphericalCapMeasure]
  · exact geometric_cap_formula hn x p h2

theorem li_lemma_1_2 :
    ∃ c>0, ∀ (n:ℕ) (hn:2≤n) (x:sphere (0:E n) 1) (t:ℝ) (_:0<t) (_:t≤Real.sqrt 2),
    let s := t*Real.sqrt (1-t^2/4)
    c*(volume:Measure (E n)).toSphere.real univ*
      (((n:ℝ)*(1-s)+s)^(-(1:ℝ)/2))*
      ((t^2*(1-t^2/4))^(((n:ℝ)-1)/2)) ≤ (volume:Measure (E n)).toSphere.real (cap x t) := by
  obtain ⟨c,cp,h⟩:=li2013_sharpened_spherical_cap_lower_bound
  refine ⟨c,cp,?_⟩
  intro n hn x t tp ht
  dsimp only
  rw [chordal_cap hn x tp.le (ht.trans ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩)),total (by omega)]
  exact h n hn t tp ht

/-- Li uses the closed cap in his formulation; the open-cap estimate implies it. -/
theorem li_closed_cap :
    ∃ c>0, ∀ (n:ℕ) (hn:2≤n) (x:sphere (0:E n) 1) (t:ℝ) (_:0<t) (_:t≤Real.sqrt 2),
    let s := t*Real.sqrt (1-t^2/4)
    c*(volume:Measure (E n)).toSphere.real univ*
      (((n:ℝ)*(1-s)+s)^(-(1:ℝ)/2))*
      ((t^2*(1-t^2/4))^(((n:ℝ)-1)/2)) ≤ (volume:Measure (E n)).toSphere.real {y | ‖(y:E n)-(x:E n)‖≤t} := by
  obtain ⟨c,cp,h⟩:=li_lemma_1_2
  refine ⟨c,cp,?_⟩
  intro n hn x t tp ht
  have sub : cap x t ⊆ {y | ‖(y:E n)-(x:E n)‖≤t} := by
    intro y hy
    change ‖(y:E n)-(x:E n)‖<t at hy
    exact hy.le
  exact (h n hn x t tp ht).trans (measureReal_mono sub)

theorem large_fraction :
    ∃ c>0, ∀ (n:ℕ) (hn:2≤n) (x:sphere (0:E n) 1) (t:ℝ)
      (_:Real.sqrt (2*(1-1/(n:ℝ)))≤t) (_:t≤2),
    c*(volume:Measure (E n)).toSphere.real univ ≤ (volume:Measure (E n)).toSphere.real (cap x t) := by
  obtain ⟨c,cp,h⟩:=large_cap_fraction
  refine ⟨c,cp,?_⟩
  intro n hn x t low high
  rw [chordal_cap hn x ((Real.sqrt_nonneg _).trans low) high,total (by omega)]
  exact h n hn t low high

theorem area_two : unitSphereArea 2=2*Real.pi := by
  unfold unitSphereArea
  norm_num [Real.Gamma_one]

theorem area_three : unitSphereArea 3=4*Real.pi := by
  unfold unitSphereArea
  rw [show ((3:ℕ):ℝ)/2=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq,Real.rpow_add_one (ne_of_gt Real.pi_pos),←Real.sqrt_eq_rpow]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)] <;> ring

end MeasuredEstimates
