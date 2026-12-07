import SurfaceMoments

noncomputable section
open MeasureTheory
namespace PolydiscMoments

theorem reciprocal {n : ℕ} (j : Fin n → ℕ) :
    (∫ z,‖monomial j z‖^2 ∂surface n)⁻¹ =
      (∏ i,((j i:ℝ)+1))/(2*Real.pi^n*(∑ i,((j i:ℝ)+1))) := by
  rw [squared_norm,inv_div]

theorem squared_positive {n : ℕ} (hn : 0<n) (j : Fin n → ℕ) :
    0 < ∫ z,‖monomial j z‖^2 ∂surface n := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have A : 0 < ∑ i,((j i:ℝ)+1) := Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty
  rw [squared_norm]
  exact div_pos (mul_pos (by positivity) A) (Finset.prod_pos fun i _=>by positivity)

end PolydiscMoments
