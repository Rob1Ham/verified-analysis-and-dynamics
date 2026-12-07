import RimMagnitudes
noncomputable section
open Real Complex
namespace HallRim

theorem physical_scale_bounds {r K M L G U V : ℝ} (rp : 0<r)
    (u : r^7*U=3/16) (v : r^3*V=1/4)
    (trace : L≤4*U*(K*r^4)+V*M) (grad : V^2/2≤G) :
    r^4*L≤((3*K+M)/4)*r ∧ r^2/32≤r^8*G := by
  constructor
  · calc _ ≤ r^4*(4*U*(K*r^4)+V*M) := mul_le_mul_of_nonneg_left trace (by positivity)
         _ = ((4*K)*(r^7*U)+M*(r^3*V))*r := by ring
         _ = _ := by rw [u,v];ring
  · calc _ = r^2*(r^3*V)^2/2 := by rw [v];ring
         _ = r^8*(V^2/2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left grad (by positivity)

end HallRim
