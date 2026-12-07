import Case70PowerLaw.CriticalSix

/-!
# Enclosures for Limits at Criticality and Periodic Solutions (`α C² = 1`)

Proves residue-class monotonicity, explicit two-number enclosures between `x n` and
`x (n+1) / x (n+2)`, characterization of all positive periodic solutions, exclusion of prime
periods `2, 3, 4, 5`, and the finite-step prime-period-six test.
-/

open Filter Topology
noncomputable section
namespace CriticalSix

/-- The signed-logarithm estimate behind `six_limits`, with its constants kept. -/
theorem signed_core {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (h0 : 0≤σ*defect (x 0) (x 1) (x 2)) (k : ℕ) :
    σ*Real.log (x 0)-σ*defect (x 0) (x 1) (x 2)≤σ*Real.log (x (6*k)) ∧
    σ*Real.log (x (6*k))≤σ*Real.log (x 0) ∧
    0≤σ*defect (x (6*k)) (x (6*k+1)) (x (6*k+2)) := by
  let d := fun n => defect (x n) (x (n+1)) (x (n+2))
  let e := fun n : ℕ => σ*(-1:ℝ)^n
  let s := fun n => e n*d n
  let u := fun n => e n*Real.log (x n)
  have eSign (n : ℕ) : e n=1 ∨ e n= -1 := by
    rcases hσ with hh|hh <;> rcases sign_or n with h'|h' <;> simp [e,hh,h']
  have esucc (n : ℕ) : e (n+1)= -e n := by simp [e,pow_succ]
  have next (n : ℕ) (hs : 0≤s n) : 0≤s (n+1) ∧ s (n+1)≤s n := by
    have ho := one_step (hx n) (hx (n+1)) (hx (n+2)) hq
    dsimp only at ho
    rw [← h n] at ho
    change (0≤d n → -d n≤d (n+1) ∧ d (n+1)≤0) ∧
        (d n≤0 → 0≤d (n+1) ∧ d (n+1)≤ -d n) at ho
    rcases eSign n with hE|hE <;> simp [s,esucc,hE] at hs ⊢
    · exact ⟨(ho.1 hs).2,by linarith [(ho.1 hs).1]⟩
    · exact ho.2 hs
  have hS (n : ℕ) : 0≤s n := by
    induction n with
    | zero => simpa [s,e,d] using h0
    | succ n ih => exact (next n ih).1
  have sm : Antitone s := antitone_nat_of_succ_le (fun n => (next n (hS n)).2)
  have sum (n : ℕ) : s n=u n+u (n+1)+u (n+2) := by
    simp only [u,s,d,defect,show n+2=(n+1)+1 by omega,esucc,neg_neg]; ring
  have inc (n : ℕ) : u (n+3)-u n=s (n+1)-s n := by
    rw [sum n,sum (n+1)]; ring
  have hU : Antitone (fun j : ℕ => u (3*j)) := by
    apply antitone_nat_of_succ_le
    intro j
    change u (3*(j+1)) ≤ u (3*j)
    rw [show 3*(j+1)=3*j+3 by omega]
    linarith [inc (3*j),sm (show 3*j≤3*j+1 by omega)]
  have hV : Monotone (fun j : ℕ => u (3*j)-s (3*j)) := by
    apply monotone_nat_of_le_succ
    intro j
    change u (3*j)-s (3*j) ≤ u (3*(j+1))-s (3*(j+1))
    rw [show 3*(j+1)=3*j+3 by omega]
    linarith [inc (3*j),sm (show 3*j+1≤3*j+3 by omega)]
  have e6 : e (6*k)=σ := by
    have : (-1:ℝ)^(6*k)=1 := by rw [pow_mul]; norm_num
    simp [e,this]
  have hu := hU (Nat.zero_le (2*k))
  have hv := hV (Nat.zero_le (2*k))
  have hs6 := hS (6*k)
  simp only [Nat.mul_zero] at hu hv
  rw [show 3*(2*k)=6*k by omega] at hu hv
  simp only [u,s,d,e6] at hu hv hs6
  have e0 : e 0=σ := by simp [e]
  simp only [e0,Nat.zero_add] at hu hv
  refine ⟨?_,hu,hs6⟩
  have : 0≤σ*defect (x (6*k)) (x (6*k+1)) (x (6*k+2)) := hs6
  linarith

/-- A shift of a solution is a solution. -/
theorem shift_sol {q : ℝ} {x : ℕ → ℝ}
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) (m : ℕ) :
    ∀ n, x (m+(n+3))=(q+x (m+(n+2)))/(x (m+(n+1))+q*x (m+n)) := by
  intro n
  have := h (m+n)
  simpa only [Nat.add_assoc] using this

/-- **Enclosure of a residue class.**  For a positive solution of the normalized
critical equation, every term `x (6k+n)` lies between `x n` and `x (n+1) / x (n+2)`. -/
theorem between {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) (n k : ℕ) :
    (x (n+1)≤x n*x (n+2) →
      x (n+1)/x (n+2)≤x (6*k+n) ∧ x (6*k+n)≤x n ∧
      x (6*k+n+1)≤x (6*k+n)*x (6*k+n+2)) ∧
    (x n*x (n+2)≤x (n+1) →
      x n≤x (6*k+n) ∧ x (6*k+n)≤x (n+1)/x (n+2) ∧
      x (6*k+n)*x (6*k+n+2)≤x (6*k+n+1)) := by
  let y := fun m => x (n+m)
  have hy : ∀ m, 0<y m := fun m => hx _
  have hrec : ∀ m, y (m+3)=(q+y (m+2))/(y (m+1)+q*y m) := shift_sol h n
  have key (m : ℕ) : defect (y m) (y (m+1)) (y (m+2)) =
      Real.log (y m*y (m+2)) - Real.log (y (m+1)) := by
    unfold defect
    rw [Real.log_mul (hy _).ne' (hy _).ne']; ring
  have ldiv : Real.log (y 1/y 2)=Real.log (y 0)-defect (y 0) (y 1) (y 2) := by
    unfold defect
    rw [Real.log_div (hy _).ne' (hy _).ne']; ring
  have idx : y (6*k)=x (6*k+n) := by simp only [y]; rw [Nat.add_comm]
  have idx1 : y (6*k+1)=x (6*k+n+1) := by simp only [y]; congr 1; omega
  have idx2 : y (6*k+2)=x (6*k+n+2) := by simp only [y]; congr 1; omega
  constructor
  · intro hd
    have h0 : 0≤(1:ℝ)*defect (y 0) (y 1) (y 2) := by
      rw [one_mul,key 0]
      have := Real.log_le_log (hy 1) (show y (0+1)≤y 0*y (0+2) from hd)
      linarith
    obtain ⟨a,b,c⟩ := signed_core hq hy hrec (Or.inl rfl) h0 k
    rw [one_mul,one_mul] at a b
    rw [one_mul,key (6*k)] at c
    rw [one_mul,← ldiv] at a
    have hpos : 0<y 1/y 2 := div_pos (hy _) (hy _)
    have r1 := (Real.log_le_log_iff hpos (hy _)).1 a
    have r2 := (Real.log_le_log_iff (hy _) (hy _)).1 b
    have r3 := (Real.log_le_log_iff (hy _) (mul_pos (hy _) (hy _))).1 (by linarith)
    rw [idx] at r1 r2 r3
    rw [idx1,idx2] at r3
    exact ⟨r1,r2,r3⟩
  · intro hd
    have h0 : 0≤(-1:ℝ)*defect (y 0) (y 1) (y 2) := by
      rw [key 0]
      have := Real.log_le_log (mul_pos (hy 0) (hy 2)) (show y 0*y (0+2)≤y (0+1) from hd)
      linarith
    obtain ⟨a,b,c⟩ := signed_core hq hy hrec (Or.inr rfl) h0 k
    rw [key (6*k)] at c
    have a' : Real.log (y (6*k))≤Real.log (y 1/y 2) := by rw [ldiv]; linarith
    have b' : Real.log (y 0)≤Real.log (y (6*k)) := by linarith
    have hpos : 0<y 1/y 2 := div_pos (hy _) (hy _)
    have r1 := (Real.log_le_log_iff (hy _) hpos).1 a'
    have r2 := (Real.log_le_log_iff (hy _) (hy _)).1 b'
    have r3 := (Real.log_le_log_iff (mul_pos (hy _) (hy _)) (hy _)).1 (by linarith)
    rw [idx] at r1 r2 r3
    rw [idx1,idx2] at r3
    exact ⟨r2,r1,r3⟩

/-- If `x (n+1) ≤ x n * x (n+2)`, the class of `n` modulo six decreases. -/
theorem class_antitone {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {n : ℕ}
    (hd : x (n+1)≤x n*x (n+2)) : Antitone (fun k : ℕ => x (6*k+n)) := by
  apply antitone_nat_of_succ_le
  intro k
  have hk := ((between hq hx h n k).1 hd).2.2
  have := ((between hq hx h (6*k+n) 1).1 hk).2.1
  rwa [show 6*1+(6*k+n)=6*(k+1)+n by omega] at this

/-- If `x n * x (n+2) ≤ x (n+1)`, the class of `n` modulo six increases. -/
theorem class_monotone {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {n : ℕ}
    (hd : x n*x (n+2)≤x (n+1)) : Monotone (fun k : ℕ => x (6*k+n)) := by
  apply monotone_nat_of_le_succ
  intro k
  have hk := ((between hq hx h n k).2 hd).2.2
  have := ((between hq hx h (6*k+n) 1).2 hk).1
  rwa [show 6*1+(6*k+n)=6*(k+1)+n by omega] at this

/-- **Enclosure of a limit.**  The limit of the class of `n` lies between `x n` and
`x (n+1) / x (n+2)`. -/
theorem limit_between {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) (n : ℕ) {l : ℝ}
    (hl : Tendsto (fun k : ℕ => x (6*k+n)) atTop (𝓝 l)) :
    (x (n+1)≤x n*x (n+2) → x (n+1)/x (n+2)≤l ∧ l≤x n) ∧
    (x n*x (n+2)≤x (n+1) → x n≤l ∧ l≤x (n+1)/x (n+2)) := by
  constructor
  · intro hd
    exact ⟨ge_of_tendsto' hl (fun k => ((between hq hx h n k).1 hd).1),
      le_of_tendsto' hl (fun k => ((between hq hx h n k).1 hd).2.1)⟩
  · intro hd
    exact ⟨ge_of_tendsto' hl (fun k => ((between hq hx h n k).2 hd).1),
      le_of_tendsto' hl (fun k => ((between hq hx h n k).2 hd).2.1)⟩

/-- Six-periodicity of `L` propagated to all multiples of six. -/
theorem per_mul {L : ℕ → ℝ} (per : ∀ i, L (i+6)=L i) (k i : ℕ) : L (6*k+i)=L i := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 6*(k+1)+i=(6*k+i)+6 by omega,per,ih]

/-- Six convergent residue classes with a six-periodic family of limits give
`x n - L n → 0`. -/
theorem tendsto_sub_periodic {x L : ℕ → ℝ} (per : ∀ i, L (i+6)=L i)
    (lim : ∀ i, Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 (L i))) :
    Tendsto (fun n => x n-L n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ex : ∀ i : ℕ, ∃ N, ∀ k≥N, dist (x (6*k+i)) (L i)<ε :=
    fun i => (Metric.tendsto_atTop.1 (lim i)) ε hε
  choose N hN using ex
  refine ⟨6*(Finset.range 6).sup N+6,fun n hn => ?_⟩
  have hi : n%6<6 := Nat.mod_lt _ (by norm_num)
  have hdm : 6*(n/6)+n%6=n := Nat.div_add_mod n 6
  have hle : N (n%6)≤(Finset.range 6).sup N := Finset.le_sup (Finset.mem_range.2 hi)
  have hk : N (n%6)≤n/6 := by omega
  have := hN (n%6) (n/6) hk
  rw [hdm] at this
  have hLn : L n=L (n%6) := by rw [← hdm,per_mul per]; rw [hdm]
  rw [Real.dist_eq] at this ⊢
  rw [sub_zero,hLn]
  exact this

/-- The six limits of a positive solution of the normalized critical equation form a
positive six-periodic solution of the same equation. -/
theorem normalized_orbit {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) :
    ∃ L : ℕ → ℝ, (∀ i,0<L i) ∧
      (∀ i,Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 (L i))) ∧
      (∀ i,L (i+6)=L i) ∧
      (∀ i,L (i+3)=(q+L (i+2))/(L (i+1)+q*L i)) := by
  choose L hL lim using six_limits hq hx h
  refine ⟨L,hL,lim,?_,?_⟩
  · intro i
    have h' := (tendsto_add_atTop_iff_nat 1).2 (lim i)
    apply tendsto_nhds_unique (lim (i+6))
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm 6 i] using h'
  · intro i
    have hd : L (i+1)+q*L i≠0 := (add_pos (hL _) (mul_pos hq (hL _))).ne'
    have hr := ((lim (i+2)).const_add q).div ((lim (i+1)).add ((lim i).const_mul q)) hd
    apply tendsto_nhds_unique (lim (i+3))
    apply hr.congr
    intro k; simpa only [Pi.div_apply,Nat.add_assoc] using (h (6*k+i)).symm

/-- **The limits of any positive solution.** -/
theorem limits_shape {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {ℓ : ℕ → ℝ}
    (lim : ∀ i,Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 (ℓ i))) :
    (∀ n,0<ℓ n) ∧ (∀ n,ℓ (n+6)=ℓ n) ∧
    (∀ n,ℓ (n+3)=(q+ℓ (n+2))/(ℓ (n+1)+q*ℓ n)) ∧
    (∀ n,ℓ n*ℓ (n+2)=ℓ (n+1) ∧ ℓ (n+3)=(ℓ n)⁻¹) := by
  obtain ⟨L,pos,limL,per,rec⟩ := normalized_orbit hq hx h
  have e : ℓ=L := funext (fun i => tendsto_nhds_unique (lim i) (limL i))
  subst e
  exact ⟨pos,per,rec,periodic_shape hq pos rec per⟩

/-- `periodic_shape` for an arbitrary period `p ≥ 1`. -/
theorem periodic_shape_any {x : ℕ → ℝ} {q : ℝ} (hq : 0<q) (hx : ∀ n,0<x n)
    (orb : ∀ n,x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {p : ℕ} (hp : 0<p)
    (per : ∀ n,x (n+p)=x n) :
    ∀ n, x n*x (n+2)=x (n+1) ∧ x (n+3)=(x n)⁻¹ := by
  let d := fun n => defect (x n) (x (n+1)) (x (n+2))
  have hdec : Antitone (fun n => |d n|) := by
    apply antitone_nat_of_succ_le; intro n
    have hs := one_step (hx n) (hx (n+1)) (hx (n+2)) hq
    dsimp only at hs;rw [←orb n] at hs
    change (0≤d n → -d n≤d (n+1) ∧ d (n+1)≤0) ∧
      (d n≤0 → 0≤d (n+1) ∧ d (n+1)≤ -d n) at hs
    rcases le_total 0 (d n) with h|h
    · rw [abs_of_nonneg h,abs_of_nonpos (hs.1 h).2];linarith [(hs.1 h).1]
    · rw [abs_of_nonpos h,abs_of_nonneg (hs.2 h).1];exact (hs.2 h).2
  intro n
  have zero : x n*x (n+2)=x (n+1) := by
    by_contra hn
    have hs := strict_defect (hx n) (hx (n+1)) (hx (n+2)) hq hn
    rw [←orb n] at hs
    have hback := hdec (show n+1≤n+p by omega)
    have he : d (n+p)=d n := by
      dsimp [d];rw [per n,show n+p+1=(n+1)+p by omega,per,show n+p+2=(n+2)+p by omega,per]
    change |d (n+p)|≤|d (n+1)| at hback
    rw [he] at hback; exact (not_lt_of_ge hback) hs
  refine ⟨zero,?_⟩
  rw [orb,←zero,inv_eq_one_div]
  apply (div_eq_div_iff (add_pos (mul_pos (hx n) (hx (n+2))) (mul_pos hq (hx n))).ne' (hx _).ne').2
  ring

/-- A sequence with `x (n+3) = 1 / x n` has period six. -/
theorem six_of_shape {L : ℕ → ℝ} (sh : ∀ n, L n*L (n+2)=L (n+1) ∧ L (n+3)=(L n)⁻¹)
    (n : ℕ) : L (n+6)=L n := by
  rw [show n+6=(n+3)+3 by omega,(sh (n+3)).2,(sh n).2,inv_inv]

/-- **The six-cycles with a smaller period.** -/
theorem one_of_periodic {L : ℕ → ℝ} (pos : ∀ n,0<L n)
    (sh : ∀ n, L n*L (n+2)=L (n+1) ∧ L (n+3)=(L n)⁻¹) {p : ℕ} (hp : 0<p) (hp6 : p<6)
    (per : ∀ n,L (n+p)=L n) (m : ℕ) : L m=1 := by
  have six := six_of_shape sh
  have inv1 : ∀ n, L (n+3)=L n → L n=1 := by
    intro n hn
    have h1 : L n*L n=1 := by
      have := (sh n).2
      rw [hn] at this
      nth_rewrite 2 [this]
      exact mul_inv_cancel₀ (pos n).ne'
    nlinarith [pos n]
  have two1 : (∀ n,L (n+2)=L n) → L m=1 := by
    intro h2
    have a : L m*L m=L (m+1) := by have := (sh m).1; rwa [h2 m] at this
    have b : L (m+3)=L (m+1) := h2 (m+1)
    have c : L (m+1)*L m=1 := by
      rw [← b,(sh m).2]; exact inv_mul_cancel₀ (pos m).ne'
    have hm := pos m
    have hcube : L m*L m*L m=1 := by rw [a]; exact c
    nlinarith [mul_pos hm hm, sq_nonneg (L m-1), sq_nonneg (L m+1)]
  interval_cases p
  · exact inv1 m (by rw [show m+3=((m+1)+1)+1 by omega,per,per,per])
  · exact two1 per
  · exact inv1 m (per m)
  · apply two1
    intro n
    have h1 : L (n+2+6)=L (n+2) := six _
    have h2 : L (n+2+6)=L n := by rw [show n+2+6=(n+4)+4 by omega,per,per]
    rw [← h1,h2]
  · apply inv1 m
    have h1 : ∀ n, L (n+1)=L n := by
      intro n
      have a : L (n+1+5)=L (n+1) := per _
      have b : L (n+1+5)=L n := by rw [show n+1+5=n+6 by omega,six]
      rw [← a,b]
    rw [show m+3=((m+1)+1)+1 by omega,h1,h1,h1]

/-- Conversely, the constant `1` solves the normalized equation for every `q > 0`. -/
theorem equilibrium_one {q : ℝ} (hq : 0<q) : (1:ℝ)=(q+1)/(1+q*1) := by
  field_simp; ring

/-- **Limit cycle: equilibrium or prime period six.** -/
theorem prime_of_ne_one {q : ℝ} (hq : 0<q) {L : ℕ → ℝ} (pos : ∀ n,0<L n)
    (per : ∀ n,L (n+6)=L n) (rec : ∀ n,L (n+3)=(q+L (n+2))/(L (n+1)+q*L n))
    {m : ℕ} (hm : L m≠1) : ∀ p : ℕ, 0<p → p<6 → ¬ ∀ n, L (n+p)=L n := by
  intro p hp hp6 hper
  exact hm (one_of_periodic pos (periodic_shape hq pos rec per) hp hp6 hper m)

/-- **A sufficient test from three consecutive terms.** -/
theorem limit_ne_one {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {n : ℕ} {l : ℝ}
    (hl : Tendsto (fun k : ℕ => x (6*k+n)) atTop (𝓝 l))
    (side : (1<x n ∧ x (n+2)<x (n+1)) ∨ (x n<1 ∧ x (n+1)<x (n+2))) : l≠1 := by
  have lb := limit_between hq hx h n hl
  have h2 := hx (n+2)
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · have hr : 1<x (n+1)/x (n+2) := (one_lt_div h2).2 b
    rcases le_total (x (n+1)) (x n*x (n+2)) with hd|hd
    · have := (lb.1 hd).1; linarith
    · have := (lb.2 hd).1; linarith
  · have hr : x (n+1)/x (n+2)<1 := (div_lt_one h2).2 b
    rcases le_total (x (n+1)) (x n*x (n+2)) with hd|hd
    · have := (lb.1 hd).2; linarith
    · have := (lb.2 hd).2; linarith

/-- **The test is also necessary.** -/
theorem prime_iff_test {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) {ℓ : ℕ → ℝ}
    (lim : ∀ i,Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 (ℓ i))) :
    (∀ p : ℕ, 0<p → p<6 → ¬ ∀ n, ℓ (n+p)=ℓ n) ↔
    ∃ n, (1<x n ∧ x (n+2)<x (n+1)) ∨ (x n<1 ∧ x (n+1)<x (n+2)) := by
  obtain ⟨pos,per,rec,sh⟩ := limits_shape hq hx h lim
  constructor
  · intro hP
    have hne : ∃ m, ℓ m≠1 := by
      by_contra hall
      have hall' : ∀ m, ℓ m=1 := fun m => by
        by_contra hm; exact hall ⟨m,hm⟩
      exact hP 1 (by norm_num) (by norm_num) (fun n => by rw [hall',hall'])
    obtain ⟨m,hm⟩ := hne
    have hratio : Tendsto (fun k : ℕ => x (6*k+(m+1))/x (6*k+(m+2))) atTop (𝓝 (ℓ m)) := by
      have hdiv := (lim (m+1)).div (lim (m+2)) (pos (m+2)).ne'
      have e : ℓ (m+1)/ℓ (m+2)=ℓ m := by
        rw [← (sh m).1]; exact mul_div_cancel_right₀ _ (pos (m+2)).ne'
      rw [e] at hdiv
      exact hdiv
    rcases lt_or_gt_of_ne hm with hlt|hgt
    · obtain ⟨k,a,b⟩ := (((lim m).eventually (gt_mem_nhds hlt)).and
        (hratio.eventually (gt_mem_nhds hlt))).exists
      exact ⟨6*k+m,Or.inr ⟨a,(div_lt_one (hx _)).1 b⟩⟩
    · obtain ⟨k,a,b⟩ := (((lim m).eventually (lt_mem_nhds hgt)).and
        (hratio.eventually (lt_mem_nhds hgt))).exists
      exact ⟨6*k+m,Or.inl ⟨a,(one_lt_div (hx _)).1 b⟩⟩
  · rintro ⟨n,side⟩
    exact prime_of_ne_one hq pos per rec (limit_ne_one hq hx h (lim n) side)

end CriticalSix
