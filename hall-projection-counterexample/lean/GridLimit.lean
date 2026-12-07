import GridStop
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace HallBrownian
variable {E : Type*} [MetricSpace E]

private def floorIndex (T s : ℝ) (N : ℕ) := ⌊s/(T/(N+1:ℕ))⌋₊

private theorem floor_comparison {T s : ℝ} (tp : 0<T) (inRange : s∈Icc 0 T) (N : ℕ) :
    floorIndex T s N≤N+1 ∧ gridTime T N (floorIndex T s N)≤s ∧
      s<gridTime T N (floorIndex T s N)+T/(N+1:ℕ) := by
  let h := T/(N+1:ℕ)
  have hp : 0<h := by dsimp [h];positivity
  have a : (floorIndex T s N:ℝ)≤s/h := Nat.floor_le (div_nonneg inRange.1 hp.le)
  have b : s/h<(floorIndex T s N:ℝ)+1 := Nat.lt_floor_add_one _
  have endt : ((N+1:ℕ):ℝ)*h=T := by dsimp [h];push_cast;field_simp
  have lower := (le_div_iff₀ hp).mp a
  have upper := (div_lt_iff₀ hp).mp b
  refine ⟨?_,lower,?_⟩
  · have h := (mul_le_mul_iff_of_pos_right hp).mp (lower.trans (inRange.2.trans_eq endt.symm))
    exact_mod_cast h
  · change s<(floorIndex T s N:ℝ)*h+h;linarith

theorem tendsto_gridStop {T : ℝ} (tp : 0<T) (Y : ℝ → E) (yc : Continuous Y)
    (K : Set E) (kc : IsClosed K) :
    Tendsto (gridStop T Y K) atTop (𝓝 (compactExit T Y K)) := by
  apply tendsto_order.mpr
  refine ⟨fun a lower => Eventually.of_forall fun N => lower.trans_le (grid_bounds tp.le Y K N).1,?_⟩
  intro b above
  let A := insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉K}
  obtain ⟨s,member,ltb⟩ := exists_lt_of_csInf_lt (show A.Nonempty from ⟨T,Or.inl rfl⟩) above
  rcases member with rfl|⟨inRange,outside⟩
  · exact Eventually.of_forall fun N => (grid_bounds tp.le Y K N).2.trans_lt ltb
  have om : IsOpen (Y ⁻¹' Kᶜ) := kc.isOpen_compl.preimage yc
  obtain ⟨δ,dp,ball⟩ := Metric.isOpen_iff.mp om s outside
  have h0 : Tendsto (fun N : ℕ => T/(N+1:ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul T
  filter_upwards [h0.eventually_lt_const dp] with N small
  let j := floorIndex T s N
  obtain ⟨index,tle,less⟩ := floor_comparison tp inRange N
  have dist : dist (gridTime T N j) s<δ := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr tle)];linarith
  have out := ball dist
  have early := stop_le_out (fun k (_ : Unit) => Y (gridTime T N k)) K () index out
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast early) (show 0≤T/(N+1:ℕ) by positivity)).trans_lt (tle.trans_lt ltb)

end HallBrownian
