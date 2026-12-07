import Case70PowerLaw.Enclosure

/-!
# The Critical Surface `α C² = 1` in Original Parameters (`z (n+3) = (α + z (n+2)) / (C z (n+1) + z n)`)

Transports `Enclosure.lean` to the original parameters `(α, C)` of Camouzis–Ladas Equation #70
via `x n = C * z n` and `q = 1 / C`, and proves existence and strict positivity of solutions
for all positive parameters and positive initial triples without division-by-zero conventions.
-/

open Filter Topology
noncomputable section
namespace CriticalSix

/-- Existence of a strictly positive solution (with strictly positive denominators at every step)
for all positive parameters `α, C > 0` and positive initial data `a, b, c > 0`. -/
theorem positive_solution_exists {α C a b c : ℝ}
    (hα : 0 < α) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ z : ℕ → ℝ, z 0 = a ∧ z 1 = b ∧ z 2 = c ∧
      (∀ n, 0 < z n) ∧
      (∀ n, 0 < C * z (n + 1) + z n) ∧
      (∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n)) := by
  let step : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun s => (s.2.1, s.2.2, (α + s.2.2) / (C * s.2.1 + s.1))
  have hpos : ∀ n, 0 < (step^[n] (a, b, c)).1 ∧
      0 < (step^[n] (a, b, c)).2.1 ∧ 0 < (step^[n] (a, b, c)).2.2 := by
    intro n
    induction n with
    | zero => exact ⟨ha, hb, hc⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨p1, p2, p3⟩
      exact ⟨p2, p3, div_pos (add_pos hα p3) (add_pos (mul_pos hC p2) p1)⟩
  let z : ℕ → ℝ := fun n => (step^[n] (a, b, c)).1
  have hz : ∀ n, 0 < z n := fun n => (hpos n).1
  have hz1 : ∀ n, z (n + 1) = (step^[n] (a, b, c)).2.1 := by
    intro n; simp only [z, Function.iterate_succ_apply', step]
  have hz2 : ∀ n, z (n + 2) = (step^[n] (a, b, c)).2.2 := by
    intro n; simp only [z, Function.iterate_succ_apply', step]
  refine ⟨z, rfl, rfl, rfl, hz, fun n => add_pos (mul_pos hC (hz (n + 1))) (hz n), fun n => ?_⟩
  simp only [z, Function.iterate_succ_apply', step]

/-- Positivity of a solution with positive initial values on the critical surface. -/
theorem crit_pos {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ}
    (h0 : 0<z 0) (h1 : 0<z 1) (h2 : 0<z 2)
    (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) : ∀ n, 0<z n := by
  have hα : 0<α := by
    by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg C)]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | n+3 =>
      rw [orb]
      exact div_pos (add_pos hα (ih _ (by omega)))
        (add_pos (mul_pos hC (ih _ (by omega))) (ih _ (by omega)))

/-- The rescaled sequence `C * z n` solves the normalized equation with `q = 1 / C`. -/
theorem crit_normal {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ} (hz : ∀ n, 0<z n)
    (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) :
    ∀ n, C*z (n+3)=(C⁻¹+C*z (n+2))/(C*z (n+1)+C⁻¹*(C*z n)) := by
  intro n
  rw [orb,inv_mul_cancel_left₀ hC.ne']
  field_simp [hC.ne', (add_pos (mul_pos hC (hz (n+1))) (hz n)).ne']
  linear_combination crit

/-- **Enclosure of a limit, original variables.** -/
theorem crit_limit_between {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ}
    (hz : ∀ n, 0<z n) (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) (n : ℕ) {l : ℝ}
    (hl : Tendsto (fun k : ℕ => z (6*k+n)) atTop (𝓝 l)) :
    (z (n+1)≤C*z n*z (n+2) → z (n+1)/(C*z (n+2))≤l ∧ l≤z n) ∧
    (C*z n*z (n+2)≤z (n+1) → z n≤l ∧ l≤z (n+1)/(C*z (n+2))) := by
  have hx : ∀ n, 0<C*z n := fun n => mul_pos hC (hz n)
  have lb := limit_between (x := fun n => C*z n) (inv_pos.mpr hC) hx
    (crit_normal hC crit hz orb) n (hl.const_mul C)
  have e1 : C*z n*(C*z (n+2))=C*(C*z n*z (n+2)) := by ring
  have e2 : C*z (n+1)/(C*z (n+2))=C*(z (n+1)/(C*z (n+2))) := by
    field_simp
  simp only [e1,e2] at lb
  constructor
  · intro hd
    have := lb.1 (mul_le_mul_of_nonneg_left hd hC.le)
    exact ⟨le_of_mul_le_mul_left this.1 hC,le_of_mul_le_mul_left this.2 hC⟩
  · intro hd
    have := lb.2 (mul_le_mul_of_nonneg_left hd hC.le)
    exact ⟨le_of_mul_le_mul_left this.1 hC,le_of_mul_le_mul_left this.2 hC⟩

/-- **Structure of the limit at criticality.** -/
theorem crit_structure {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ}
    (h0 : 0<z 0) (h1 : 0<z 1) (h2 : 0<z 2)
    (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) :
    ∃ ℓ : ℕ → ℝ,
      (∀ n, 0<ℓ n) ∧
      (∀ n, ℓ (n+3)=(α+ℓ (n+2))/(C*ℓ (n+1)+ℓ n)) ∧
      (∀ n, ℓ (n+6)=ℓ n) ∧
      (∀ i, Tendsto (fun k : ℕ => z (6*k+i)) atTop (𝓝 (ℓ i))) ∧
      Tendsto (fun n => z n-ℓ n) atTop (𝓝 0) ∧
      (∀ n, C*ℓ n*ℓ (n+2)=ℓ (n+1) ∧ ℓ (n+3)=1/(C^2*ℓ n)) ∧
      ((∀ p : ℕ, 0<p → p<6 → ¬ ∀ n, ℓ (n+p)=ℓ n) ↔ ∃ n, ℓ n≠1/C) ∧
      ((∀ p : ℕ, 0<p → p<6 → ¬ ∀ n, ℓ (n+p)=ℓ n) ↔
        ∃ n, (1/C<z n ∧ z (n+2)<z (n+1)) ∨ (z n<1/C ∧ z (n+1)<z (n+2))) := by
  have hz := crit_pos hC crit h0 h1 h2 orb
  obtain ⟨-,L,pos,lim,per,rec⟩ := critical_orbit hC crit h0 h1 h2 orb
  have hx : ∀ n, 0<C*z n := fun n => mul_pos hC (hz n)
  have hn := crit_normal hC crit hz orb
  have hq : 0<C⁻¹ := inv_pos.mpr hC
  have limx : ∀ i, Tendsto (fun k : ℕ => C*z (6*k+i)) atTop (𝓝 (C*L i)) :=
    fun i => (lim i).const_mul C
  obtain ⟨posx,perx,recx,shx⟩ :=
    limits_shape (x := fun n => C*z n) (ℓ := fun n => C*L n) hq hx hn limx
  have tr : (∀ p : ℕ, 0<p → p<6 → ¬ ∀ n, C*L (n+p)=C*L n) ↔
      (∀ p : ℕ, 0<p → p<6 → ¬ ∀ n, L (n+p)=L n) := by
    constructor
    · intro hP p hp hp6 hper
      exact hP p hp hp6 (fun n => by rw [hper n])
    · intro hP p hp hp6 hper
      exact hP p hp hp6 (fun n => mul_left_cancel₀ hC.ne' (hper n))
  have one_iff : ∀ n, C*L n=1 ↔ L n=1/C := by
    intro n
    constructor
    · intro h; rw [eq_div_iff hC.ne']; linarith
    · intro h; rw [h]; field_simp
  refine ⟨L,pos,rec,per,lim,tendsto_sub_periodic per lim,?_,?_,?_⟩
  · intro n
    have a := (shx n).1
    have b := (shx n).2
    constructor
    · have : C*(C*L n*L (n+2))=C*L (n+1) := by rw [← a]; ring
      exact mul_left_cancel₀ hC.ne' this
    · rw [eq_div_iff (mul_pos (pow_pos hC 2) (pos n)).ne']
      rw [show L (n+3)*(C^2*L n)=(C*L (n+3))*(C*L n) by ring,b,
        inv_mul_cancel₀ (mul_pos hC (pos n)).ne']
  · rw [← tr]
    constructor
    · intro hP
      by_contra hall
      have hall' : ∀ m, L m=1/C := fun m => by
        by_contra hm; exact hall ⟨m,hm⟩
      exact hP 1 (by norm_num) (by norm_num) (fun n => by rw [hall',hall'])
    · rintro ⟨m,hm⟩
      exact prime_of_ne_one (L := fun n => C*L n) hq posx perx recx (m := m)
        (fun h => hm ((one_iff m).1 h))
  · rw [← tr]
    have key := prime_iff_test (x := fun n => C*z n) (ℓ := fun n => C*L n) hq hx hn limx
    rw [key]
    apply exists_congr
    intro n
    have a1 : 1<C*z n ↔ 1/C<z n := (div_lt_iff₀' hC).symm
    have a2 : C*z n<1 ↔ z n<1/C := (lt_div_iff₀' hC).symm
    have a3 : C*z (n+2)<C*z (n+1) ↔ z (n+2)<z (n+1) :=
      ⟨fun h => lt_of_mul_lt_mul_left h hC.le,fun h => mul_lt_mul_of_pos_left h hC⟩
    have a4 : C*z (n+1)<C*z (n+2) ↔ z (n+1)<z (n+2) :=
      ⟨fun h => lt_of_mul_lt_mul_left h hC.le,fun h => mul_lt_mul_of_pos_left h hC⟩
    simp only [a1,a2,a3,a4]

/-- **Constant starts.**  For `z 0 = z 1 = z 2 = t` with `t > 0`, `t ≠ 1 / C`, the test
of `crit_structure` succeeds at `n = 1`. -/
theorem crit_constant_test {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ} {t : ℝ}
    (ht : 0<t) (hne : t≠1/C) (h0 : z 0=t) (h1 : z 1=t) (h2 : z 2=t)
    (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) :
    (1/C<z 1 ∧ z 3<z 2) ∨ (z 1<1/C ∧ z 2<z 3) := by
  have h3 : z 3=(α+t)/(C*t+t) := by
    rw [show z 3=(α+z 2)/(C*z 1+z 0) from orb 0,h0,h1,h2]
  have hden : 0<C*t+t := by positivity
  have hs0 : 0<C*t := mul_pos hC ht
  have e1 : C^2*(α+t)=1+C*(C*t) := by linear_combination crit
  have e2 : C^2*(t*(C*t+t))=(C*t)^2*C+(C*t)^2 := by ring
  have hC2 : 0<C^2 := pow_pos hC 2
  rw [h1,h2,h3]
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · right
    have hs : C*t<1 := (lt_div_iff₀' hC).1 hlt
    refine ⟨hlt,?_⟩
    rw [lt_div_iff₀ hden]
    have : (C*t)^2*C+(C*t)^2<1+C*(C*t) := by
      nlinarith [mul_pos hC (mul_pos hs0 (sub_pos.2 hs)),mul_pos hs0 (sub_pos.2 hs)]
    have h3' : C^2*(t*(C*t+t))<C^2*(α+t) := by rw [e1,e2]; exact this
    exact lt_of_mul_lt_mul_left h3' hC2.le
  · left
    have hs : 1<C*t := (div_lt_iff₀' hC).1 hgt
    refine ⟨hgt,?_⟩
    rw [div_lt_iff₀ hden]
    have : 1+C*(C*t)<(C*t)^2*C+(C*t)^2 := by
      nlinarith [mul_pos hC (mul_pos hs0 (sub_pos.2 hs)),mul_pos hs0 (sub_pos.2 hs)]
    have h3' : C^2*(α+t)<C^2*(t*(C*t+t)) := by rw [e1,e2]; exact this
    exact lt_of_mul_lt_mul_left h3' hC2.le

/-- **Periodic solutions at criticality.** -/
theorem crit_periodic {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ} (hz : ∀ n, 0<z n)
    (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) {p : ℕ} (hp : 0<p)
    (per : ∀ n, z (n+p)=z n) :
    (∀ n, C*z n*z (n+2)=z (n+1) ∧ z (n+3)=1/(C^2*z n)) ∧
    (∀ n, z (n+6)=z n) ∧
    ((∀ n, z n=1/C) ∨ ∀ p' : ℕ, 0<p' → p'<6 → ¬ ∀ n, z (n+p')=z n) := by
  have hx : ∀ n, 0<C*z n := fun n => mul_pos hC (hz n)
  have hn := crit_normal hC crit hz orb
  have hq : 0<C⁻¹ := inv_pos.mpr hC
  have sh := periodic_shape_any (x := fun n => C*z n) hq hx hn hp
    (fun n => by simp only [per n])
  have six := six_of_shape sh
  refine ⟨?_,fun n => mul_left_cancel₀ hC.ne' (six n),?_⟩
  · intro n
    have a := (sh n).1
    have b := (sh n).2
    constructor
    · have : C*(C*z n*z (n+2))=C*z (n+1) := by rw [← a]; ring
      exact mul_left_cancel₀ hC.ne' this
    · rw [eq_div_iff (mul_pos (pow_pos hC 2) (hz n)).ne']
      rw [show z (n+3)*(C^2*z n)=(C*z (n+3))*(C*z n) by ring,b,
        inv_mul_cancel₀ (mul_pos hC (hz n)).ne']
  · by_cases hall : ∀ n, z n=1/C
    · exact Or.inl hall
    · right
      intro p' hp' hp6 hper
      apply hall
      intro m
      have := one_of_periodic (L := fun n => C*z n) hx sh hp' hp6
        (fun n => by simp only [hper n]) m
      rw [eq_div_iff hC.ne']; linarith

/-- **The six-cycles are solutions.** -/
theorem crit_shape_solves {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {z : ℕ → ℝ}
    (hz : ∀ n, 0<z n) (sh : ∀ n, z (n+2)=z (n+1)/(C*z n)) :
    ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n) := by
  intro n
  have a := sh n
  have b : z (n+3)=z (n+2)/(C*z (n+1)) := sh (n+1)
  have hn := hz n
  have h1 := hz (n+1)
  have h2 := hz (n+2)
  have e1 : z (n+1)=C*z n*z (n+2) := by rw [a]; field_simp
  rw [b,div_eq_div_iff (by positivity) (by positivity),e1]
  linear_combination (-(z n*z (n+2)))*crit

/-- A positive sequence with `z (n+2) = z (n+1) / (C * z n)` has period six. -/
theorem crit_shape_six {C : ℝ} (hC : 0<C) {z : ℕ → ℝ}
    (hz : ∀ n, 0<z n) (sh : ∀ n, z (n+2)=z (n+1)/(C*z n)) : ∀ n, z (n+6)=z n := by
  have three : ∀ n, z (n+3)=1/(C^2*z n) := by
    intro n
    have a := sh n
    have b : z (n+3)=z (n+2)/(C*z (n+1)) := sh (n+1)
    have hn := hz n
    have h1 := hz (n+1)
    rw [b,a]; field_simp
  intro n
  have hn := hz n
  rw [show n+6=(n+3)+3 by omega,three,three]; field_simp

/-- **Existence of the two-parameter family.** -/
theorem crit_family {α C : ℝ} (hC : 0<C) (crit : α*C^2=1) {φ ψ : ℝ} (hφ : 0<φ) (hψ : 0<ψ) :
    ∃ z : ℕ → ℝ, z 0=φ ∧ z 1=ψ ∧ (∀ n, 0<z n) ∧ (∀ n, z (n+2)=z (n+1)/(C*z n)) ∧
      (∀ n, z (n+6)=z n) ∧ (∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) := by
  let step : ℝ × ℝ → ℝ × ℝ := fun s => (s.2,s.2/(C*s.1))
  have hpos : ∀ n, 0<(step^[n] (φ,ψ)).1 ∧ 0<(step^[n] (φ,ψ)).2 := by
    intro n
    induction n with
    | zero => exact ⟨hφ,hψ⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.2,div_pos ih.2 (mul_pos hC ih.1)⟩
  have hz : ∀ n, 0<(step^[n] (φ,ψ)).1 := fun n => (hpos n).1
  have sh : ∀ n, (step^[n+2] (φ,ψ)).1=(step^[n+1] (φ,ψ)).1/(C*(step^[n] (φ,ψ)).1) := by
    intro n
    simp only [Function.iterate_succ_apply',step]
  exact ⟨fun n => (step^[n] (φ,ψ)).1,rfl,rfl,hz,sh,crit_shape_six hC hz sh,
    crit_shape_solves hC crit hz sh⟩

end CriticalSix
