import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

noncomputable section
open Set Metric NormedSpace
namespace HallTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def rayRadii (s : Set E) : Set ℝ := {r | ∃ e : E, ‖e‖=1 ∧ r • e ∈ s}

private theorem open_rayRadii {s : Set E} (hs : IsOpen s) : IsOpen (rayRadii s) := by
  have eqn : rayRadii s = ⋃ e : {x : E // ‖x‖=1}, (fun r : ℝ => r • (e:E)) ⁻¹' s := by
    ext r; simp [rayRadii]
  rw [eqn]
  apply isOpen_iUnion;intro e
  exact hs.preimage (continuous_id.smul continuous_const)

/-- For a closed obstacle supported on finitely many radii, a single
open passage on every sphere suffices to connect its complement. -/
theorem connected_complement (hd : 1<Module.rank ℝ E) {F : Set E}
    (hF : IsClosed F) {D : Set ℝ} (hD : D.Finite) (support : ∀ x∈F, ‖x‖∈D)
    (passage : ∀ r : ℝ, |r|<1 → ∃ e : E, ‖e‖=1 ∧ r • e∉F) :
    IsPathConnected (ball (0:E) 1 \ F) := by
  let S := ball (0:E) 1 \ F
  have hop : IsOpen S := isOpen_ball.sdiff hF
  apply hop.isConnected_iff_isPathConnected.mp
  obtain ⟨e0,he0,zero⟩ := passage 0 (by norm_num)
  have zero_mem : (0:E)∈S := ⟨by simp,by simpa using zero⟩
  refine ⟨⟨0,zero_mem⟩,?_⟩
  intro U V hU hV cover u_non v_non
  let A := rayRadii (S ∩ U)
  let B := rayRadii (S ∩ V)
  have ha : IsOpen A := open_rayRadii (hop.inter hU)
  have hb : IsOpen B := open_rayRadii (hop.inter hV)
  have hcover : Ioo (-1:ℝ) 1 ⊆ A ∪ B := by
    intro r hr
    have hr' := abs_lt.mpr hr
    obtain ⟨e,he,havoid⟩ := passage r hr'
    have hball : r • e∈ball (0:E) 1 := by simpa [mem_ball, norm_smul,he] using hr'
    have hs : r • e∈S := ⟨hball,havoid⟩
    rcases cover hs with h|h
    · exact Or.inl ⟨e,he,hs,h⟩
    · exact Or.inr ⟨e,he,hs,h⟩
  have nonempty (W : Set E) (hW : (S∩W).Nonempty) : (Ioo (-1:ℝ) 1 ∩ rayRadii (S∩W)).Nonempty := by
    obtain ⟨x,hx,hxW⟩ := hW
    have hr : ‖x‖<1 := by simpa [S,mem_ball] using hx.1
    refine ⟨‖x‖,⟨by linarith [norm_nonneg x],hr⟩,?_⟩
    by_cases he : x=0
    · subst x; exact ⟨e0,he0,by simpa using And.intro hx hxW⟩
    · exact ⟨normalize x,norm_normalize he,by simpa [norm_smul_normalize] using And.intro hx hxW⟩
  have overlap := isPreconnected_Ioo A B ha hb hcover (nonempty U u_non) (nonempty V v_non)
  obtain ⟨r,hr⟩ := overlap
  have op : IsOpen (Ioo (-1:ℝ) 1 ∩ (A∩B)) := isOpen_Ioo.inter (ha.inter hb)
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp op r hr
  have hI : (Ioo (r-ε) (r+ε)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t,ht,avoid⟩ := hI.exists_notMem_finite (hD.union (hD.image (fun z => -z)))
  have hit : t∈Ioo (-1:ℝ) 1 ∩ (A∩B) := by
    apply hsub; rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2]
  have hab : |t|∉D := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h];exact fun hm => avoid (Or.inl hm)
    · rw [abs_of_nonpos h];exact fun hm => avoid (Or.inr ⟨-t,hm,neg_neg _⟩)
  obtain ⟨e₁,h1,hs1,hu⟩ := hit.2.1
  obtain ⟨e₂,h2,hs2,hv⟩ := hit.2.2
  let shell := sphere (0:E) |t|
  have allsafe : shell⊆S := by
    intro x hx
    have hnorm : ‖x‖=|t| := by simpa [shell,mem_sphere] using hx
    refine ⟨by simpa [mem_ball,hnorm] using abs_lt.mpr hit.1,fun h => hab (hnorm ▸ support x h)⟩
  have hc := isPreconnected_sphere hd (0:E) |t| U V hU hV (allsafe.trans cover)
    ⟨t • e₁,by simp [mem_sphere,norm_smul,h1],hu⟩
    ⟨t • e₂,by simp [mem_sphere,norm_smul,h2],hv⟩
  obtain ⟨x,hx,hs⟩ := hc
  exact ⟨x,allsafe hx,hs⟩

end HallTopology
