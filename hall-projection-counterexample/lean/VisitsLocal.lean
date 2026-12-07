import GridProjection

noncomputable section
open Set NormedSpace
namespace HallGrid
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

theorem gridRank_lt {n : ℕ} {k : Fin (dimension n) → ℤ} (hk : isIndex (mesh n) k) :
    gridRank n k < (2*mesh n+1)^dimension n := by
  let d := dimension n
  let a := 2 * mesh n
  have hsum : (∑ i : Fin d, (a+1)^(d-1-i.val)) = ∑ i ∈ Finset.range d, (a+1)^i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (a+1)^(d-1-i))]
    exact Finset.sum_range_reflect (fun i => (a+1)^i) d
  have hdigit (i : Fin d) : (k i + (mesh n:ℤ)).toNat ≤ a := by
    have hi := (hk.2 i).2
    dsimp [a]; omega
  have hle : gridRank n k ≤ ∑ i : Fin d, a*(a+1)^(d-1-i.val) := by
    unfold gridRank
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hdigit i)
  rw [← Finset.mul_sum,hsum,mul_comm] at hle
  have hgeom := geom_sum_mul_add a d
  dsimp only [d,a] at *
  omega

def nodeTime (n j : ℕ) (k : Fin (dimension n) → ℤ) :=
  3/8 + ∑ i ∈ Finset.range j, letter n i k * timeGap n i / 2

private theorem sign_norm (n i : ℕ) (k : Fin (dimension n) → ℤ) : |letter n i k|=1 := by
  unfold letter
  split
  · change |if Even _ then (1:ℝ) else -1|=1
    split <;> norm_num
  · norm_num

private theorem gap_pos' (n i : ℕ) : 0<timeGap n i := timeGap_pos_grid n i

private theorem gap_step (n i : ℕ) : timeGap n (i+1) ≤ timeGap n i/2 := timeGap_step_le_half n i

/-- The tail of the node times, with the last half-gap still available
for the shell offset and for a visit time. -/
theorem node_tail {n j m : ℕ} (hjm : j ≤ m) (k : Fin (dimension n) → ℤ) :
    |nodeTime n m k-nodeTime n j k|+timeGap n m ≤ timeGap n j := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have id : nodeTime n (m+1) k = nodeTime n m k+letter n m k*timeGap n m/2 := by
      unfold nodeTime; rw [Finset.sum_range_succ]; ring
    have h := gap_step n m
    have ha : |letter n m k*timeGap n m/2|=timeGap n m/2 := by
      rw [abs_div,abs_mul,sign_norm,abs_of_pos (gap_pos' ..),one_mul]; norm_num
    rw [id,show nodeTime n m k+letter n m k*timeGap n m/2-nodeTime n j k =
      (nodeTime n m k-nodeTime n j k)+letter n m k*timeGap n m/2 by ring]
    linarith [abs_add_le (nodeTime n m k-nodeTime n j k) (letter n m k*timeGap n m/2)]

theorem shell_sq_offset {n : ℕ} {k : Fin (dimension n) → ℤ} (hk : isIndex (mesh n) k) :
    0 ≤ (shellRadius n k)^2-nodeTime n n k ∧
      (shellRadius n k)^2-nodeTime n n k ≤ timeGap n n/4 := by
  let B := (2*mesh n+1)^(dimension n)
  have hb : (0:ℝ)<(B:ℝ)+1 := by positivity
  have hrank := gridRank_lt hk
  have hr : (gridRank n k:ℝ)+1 ≤ (B:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hrank.le
  have g := gap_pos' n n
  let δ := timeGap n n /4 * ((gridRank n k:ℝ)+1)/((B:ℝ)+1)
  have dpos : 0≤δ := by dsimp [δ]; positivity
  have dle : δ≤timeGap n n/4 := by
    apply (div_le_iff₀ hb).2; gcongr
  have node := node_tail (n:=n) (j:=0) (m:=n) (Nat.zero_le _) k
  have n0 : nodeTime n 0 k=3/8 := by simp [nodeTime]
  rw [n0] at node
  have g0 : timeGap n 0=1/16 := by simp [timeGap]
  rw [g0] at node
  have hnode : 0<nodeTime n n k := by linarith [(le_abs_self (-(nodeTime n n k-3/8))),abs_neg (nodeTime n n k-3/8)]
  change 0≤(Real.sqrt (nodeTime n n k+δ))^2-_ ∧ _≤_
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨by linarith,by change (Real.sqrt (nodeTime n n k+δ))^2-nodeTime n n k≤_; rw [Real.sq_sqrt (by positivity)]; linarith⟩

theorem node_bounds {n j : ℕ} (k : Fin (dimension n) → ℤ) :
    5/16 < nodeTime n j k ∧ nodeTime n j k < 7/16 := by
  have h := node_tail (n:=n) (Nat.zero_le j) k
  have h0 : nodeTime n 0 k=3/8 := by simp [nodeTime]
  have hg : timeGap n 0=1/16 := by simp [timeGap]
  rw [h0,hg] at h
  have h' := abs_le.mp (show |nodeTime n j k - 3/8| ≤ 1/16-timeGap n j by linarith)
  have := gap_pos' n j
  constructor <;> linarith

theorem radius_bounds {n : ℕ} {k : Fin (dimension n) → ℤ} (hk : isIndex (mesh n) k) :
    1/2 < shellRadius n k ∧ shellRadius n k < 3/4 := by
  have hr := shell_sq_offset hk
  have ht := node_bounds (j:=n) k
  have hg := node_tail (n:=n) (Nat.zero_le n) k
  have g0 : timeGap n 0=1/16 := by simp [timeGap]
  rw [g0] at hg
  have hg' := abs_nonneg (nodeTime n n k-nodeTime n 0 k)
  have hR : 0≤ shellRadius n k := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- One containment holds simultaneously at every visit of every path whose
squared radial coordinate stays within hₙ/4 of time over the interval. -/
theorem every_visit {n j : ℕ} (hj : j≤n) {k : Fin (dimension n) → ℤ}
    (hk : isIndex (mesh n) k) {Y : ℝ → Vec (dimension n)} {I : Set ℝ}
    (radial : ∀ s∈I, |‖Y s‖^2-s|≤timeGap n n/4)
    {s : ℝ} (hs : s∈I) {θ : Vec (dimension n)} (hθ : ‖θ‖=1)
    (hit : Y s=shellRadius n k • θ) :
    |s-nodeTime n j k|<timeGap n j ∧
      |(shellRadius n k)^2-nodeTime n j k|<timeGap n j := by
  have off := shell_sq_offset hk
  have tail := node_tail hj k
  have gap := gap_pos' n n
  have t := abs_le.mp (show |nodeTime n n k - nodeTime n j k|≤timeGap n j-timeGap n n by linarith)
  have r := radial s hs
  have r0 : 0 ≤ shellRadius n k := Real.sqrt_nonneg _
  rw [hit,norm_smul,Real.norm_eq_abs,abs_of_nonneg r0,hθ,mul_one] at r
  have r' := abs_le.mp r
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

omit [HallGrid.ExtraDimensions] in
/-- Noncrossing of an integer boundary of the phase. The quantifier
over integers covers both ends of the entire unit interval. -/
theorem same_floor {a b ε : ℝ} (hd : ∀ m : ℤ, ε < |a-(m:ℝ)|) (hab : |a-b|≤ε) : ⌊a⌋=⌊b⌋ := by
  have lo := Int.floor_le a
  have hi := Int.lt_floor_add_one a
  have dl := hd ⌊a⌋
  have dh := hd (⌊a⌋+1)
  rw [abs_of_nonneg (sub_nonneg.mpr lo)] at dl
  push_cast at dh
  rw [abs_of_neg (sub_neg.mpr hi)] at dh
  have ab := abs_le.mp hab
  symm
  exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩

private theorem Kpos (n : ℕ) : 0 < scaleK n := scaleK_pos n
private theorem Lpos (n i : ℕ) : 0 < frequency n i := frequency_pos n i

theorem frequency_gap (n i : ℕ) :
    4*(frequency n i:ℝ)*(scaleK n:ℝ)^2*timeGap n (i+1) ≤ 1 := frequency_gap_grid n i

omit [HallGrid.ExtraDimensions] in
private theorem reciprocal_radius {R t h : ℝ} (hR : 1/2 < R) (ht : 1/4 < t)
    (hd : |R^2-t|≤h) : |R⁻¹-(Real.sqrt t)⁻¹|≤4*h := by
  let b := Real.sqrt t
  have hsq : b^2=t := Real.sq_sqrt (by linarith)
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have hb : 1/2<b := by nlinarith
  have hR0 : 0<R := by linarith
  have hb' : 0<b := by linarith
  have id : R⁻¹-b⁻¹=(-(R^2-t))/((R*b)*(R+b)) := by rw [← hsq]; field_simp; ring
  change |R⁻¹-b⁻¹|≤_
  rw [id,abs_div,abs_neg,abs_of_pos (mul_pos (mul_pos hR0 hb') (add_pos hR0 hb'))]
  apply (div_le_iff₀ (by positivity)).2
  have den : 1/4 ≤ R*b*(R+b) := calc
    _ ≤ R*b*1 := by rw [mul_one]; nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) (sub_nonneg.mpr hb.le)]
    _ ≤ _ := by gcongr; linarith
  have hh := (abs_nonneg (R^2-t)).trans hd
  nlinarith [mul_le_mul_of_nonneg_left den hh]

/-- Comparison between the angular phase at every hit and the phase tested
at the node time. The two exceptional-event bounds concern the actual
coordinate path at that time and its increments throughout the time window. -/
theorem visit_phase {n i : ℕ} (hi : i<n) {k : Fin (dimension n) → ℤ}
    (hk : isIndex (mesh n) k) {Y : ℝ → Vec (dimension n)} {I : Set ℝ}
    (radial : ∀ s∈I, |‖Y s‖^2-s| ≤ timeGap n n/4)
    {s : ℝ} (hs : s∈I) {θ : Vec (dimension n)} (hθ : ‖θ‖=1)
    (hit : Y s=shellRadius n k • θ)
    (hcap : ‖θ-normalize (lattice k)‖≤capChord n)
    {B : ℝ → ℝ} (coord : ∀ u, B u = Real.sqrt (dimension n) * Y u ⟨i,hi.trans_le (dimension_ge_depth n)⟩)
    (mag : |B (nodeTime n (i+1) k)| ≤ scaleK n)
    (inc : ∀ u∈I, |u-nodeTime n (i+1) k|<timeGap n (i+1) →
      |B u-B (nodeTime n (i+1) k)| ≤ 1/((scaleK n:ℝ)*frequency n i)) :
    let phase := (frequency n i:ℝ)* B (nodeTime n (i+1) k)/Real.sqrt (nodeTime n (i+1) k)
    let center := normalize (lattice k) ⟨i,hi.trans_le (dimension_ge_depth n)⟩
    |phase - (frequency n i:ℝ)*Real.sqrt (dimension n)*center| ≤ 4/(scaleK n:ℝ) := by
  dsimp only
  let K : ℝ := scaleK n
  let L : ℝ := frequency n i
  let R := shellRadius n k
  let t := nodeTime n (i+1) k
  let g := timeGap n (i+1)
  let d := Real.sqrt (dimension n)
  let j : Fin (dimension n) := ⟨i,hi.trans_le (dimension_ge_depth n)⟩
  let c := normalize (lattice k) j
  have hK : 0<K := by dsimp [K]; exact_mod_cast Kpos n
  have hL : 0<L := by dsimp [L]; exact_mod_cast Lpos n i
  have hlast : 0<(frequency n (n-1):ℝ) := by exact_mod_cast Lpos n (n-1)
  have hd : 0<d := by dsimp [d]; apply Real.sqrt_pos.2; exact_mod_cast dimension_pos n
  have Rb := (radius_bounds hk).1
  have Rpos : 0<R := by dsimp [R]; linarith
  have tpos : 1/4<t := by have := (node_bounds (j:=i+1) k).1; dsimp [t]; linarith
  have hv := every_visit (j:=i+1) (Nat.succ_le_of_lt hi) hk radial hs hθ hit
  have reci := reciprocal_radius Rb tpos hv.2.le
  have ineq := inc s hs hv.1
  have prod := frequency_gap n i
  have LF : L ≤ frequency n (n-1) := by
    dsimp [L]
    exact_mod_cast frequency_mono n (by omega : i ≤ n - 1)
  have cdiff : |θ j-c|≤capChord n := (PiLp.norm_apply_le (θ-normalize (lattice k)) j).trans hcap
  have hangle : L*d*|θ j-c|≤1/K := by
    calc _ ≤ L*d*capChord n := by gcongr
         _ ≤ (frequency n (n-1):ℝ)*d*capChord n := by gcongr; unfold capChord; positivity [Kpos n,Lpos n (n-1)]
         _ = _ := by change _*d*(1/(K*_ *d))=_; field_simp
  have id : B s = d*R*θ j := by rw [coord,hit]; change d*(R*θ j)=_; ring
  have inc2 : L*|B s-B t|/R ≤ 2/K := by
    apply (div_le_iff₀ Rpos).2
    have ha : L*|B s-B t| ≤ 1/K := calc
      _ ≤ L*(1/(K*L)) := by gcongr
      _ = _ := by field_simp
    have hh : 1/K ≤ 2/K*R := by have := Rb; change 1/2<R at this; field_simp; linarith
    exact ha.trans hh
  have rad2 : L*|B t| * |R⁻¹-(Real.sqrt t)⁻¹| ≤ 1/K := by
    calc _ ≤ L*K*(4*g) := by gcongr
         _ ≤ _ := by apply (le_div_iff₀ hK).2; change 4*L*K^2*g≤1 at prod; nlinarith only [prod]
  have phase_id : L*d*θ j-L*B t/Real.sqrt t =
    L*(B s-B t)/R+L*B t*(R⁻¹-(Real.sqrt t)⁻¹) := by rw [id]; field_simp; ring
  have ha : |L*d*θ j-L*B t/Real.sqrt t| ≤ 3/K := by
    rw [phase_id]
    apply (abs_add_le ..).trans
    rw [abs_div,abs_of_pos Rpos,abs_mul,abs_of_pos hL,abs_mul,abs_mul,abs_of_pos hL]
    exact (add_le_add inc2 rad2).trans_eq (by ring)
  change |L*B t/Real.sqrt t-L*d*c| ≤ 4/K
  calc _ ≤ |L*B t/Real.sqrt t-L*d*θ j|+|L*d*θ j-L*d*c| := abs_sub_le ..
       _ ≤ _ := by rw [abs_sub_comm (L*B t/_),← mul_sub,abs_mul,abs_of_pos (mul_pos hL hd)]; exact (add_le_add ha hangle).trans_eq (by ring)

/-- Fix a whole sample path and the times before exit. On the complement of
the radial and node exceptions every cap visit matches all the incoming edge
signs of a single leaf, the one prescribed by the grid vector. -/
theorem every_hit_matches {n : ℕ} {Y : ℝ → Vec (dimension n)} {I : Set ℝ}
    (radial : ∀ s∈I, |‖Y s‖^2-s| ≤ timeGap n n/4)
    (B : Fin (dimension n) → ℝ → ℝ)
    (coord : ∀ j u, B j u = Real.sqrt (dimension n) * Y u j)
    (good : ∀ k, isIndex (mesh n) k → ∀ i (hi : i<n),
      let t := nodeTime n (i+1) k
      let j : Fin (dimension n) := ⟨i,hi.trans_le (dimension_ge_depth n)⟩
      let A := (frequency n i:ℝ)*B j t/Real.sqrt t
      (∀ m : ℤ, 5/(scaleK n:ℝ) < |A-(m:ℝ)|) ∧ |B j t| ≤ scaleK n ∧
      (∀ u∈I, |u-t|<timeGap n (i+1) → |B j u-B j t| ≤ 1/((scaleK n:ℝ)*frequency n i))) :
    ∀ s∈I, Y s∈obstacle (mesh n) (capChord n) (shellRadius n) →
      ∃ k, isIndex (mesh n) k ∧ ∀ i (hi : i<n),
        let t := nodeTime n (i+1) k
        let j : Fin (dimension n) := ⟨i,hi.trans_le (dimension_ge_depth n)⟩
        letter n i k = if Even ⌊(frequency n i:ℝ)*B j t/Real.sqrt t⌋ then 1 else -1 := by
  rintro s hs ⟨k,hk,θ,hθ,hcap,hit⟩
  refine ⟨k,hk,?_⟩
  intro i hi
  let j : Fin (dimension n) := ⟨i,hi.trans_le (dimension_ge_depth n)⟩
  obtain ⟨hfar,hmag,hinc⟩ := good k hk i hi
  have phase := visit_phase hi hk radial hs hθ hit hcap (coord j) hmag hinc
  have hK : (0:ℝ)<scaleK n := by exact_mod_cast Kpos n
  have hdist := same_floor hfar (phase.trans (by apply div_le_div_of_nonneg_right _ hK.le; norm_num))
  let t := nodeTime n (i+1) k
  let A := (frequency n i:ℝ)*B j t/Real.sqrt t
  let c := (frequency n i:ℝ)*Real.sqrt (dimension n) * normalize (lattice k) j
  change ⌊A⌋=⌊c⌋ at hdist
  rw [letter, dif_pos (hi.trans_le (dimension_ge_depth n))]
  change (if Even ⌊c⌋ then (1:ℝ) else -1)=(if Even ⌊A⌋ then 1 else -1)
  rw [hdist]

end HallGrid
