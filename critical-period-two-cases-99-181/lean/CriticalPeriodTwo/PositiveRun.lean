import CriticalPeriodTwo.PositiveWindows

noncomputable section
open Filter Topology
namespace PositiveBounds

theorem high_upper {b g w a h z : ℝ} (hb : 0<b) (hg : 0<g) (hw : 0<w)
    (ha : w≤a) (hz : w≤z) (hh : 0<h) :
    step b g a h z ≤ 1+(g/((b+1)*w))*h := by
  have hD : 0<b*z+a := by nlinarith only [mul_pos hb (hw.trans_le hz),hw.trans_le ha]
  have hW : 0<(b+1)*w := by positivity
  have hDW : (b+1)*w≤b*z+a := by nlinarith only [mul_le_mul_of_nonneg_left hz hb.le,ha]
  have coeff : 0≤g/((b+1)*w)*h := by positivity
  have heq : (g/((b+1)*w)*h)*((b+1)*w)=g*h := by field_simp
  apply (div_le_iff₀ hD).2
  nlinarith only [mul_le_mul_of_nonneg_left hDW coeff,heq,mul_pos hb (hw.trans_le hz)]

theorem from_windows {R k c : ℝ} {J : ℕ} {H : ℕ → ℝ} (hR : 0<R) (hk : 1≤k)
    (hc0 : 0≤c) (hc : c<1) (hg : ∀ j, H (j+1)≤k*H j) (init : 0<H 0)
    (plateau : ∀ s, (∀ i≤J,R≤H (s+i)) → H (s+J+1)≤1+c*H (s+J)) :
    ∃ U : ℝ, ∀ n,H n≤U := by
  have hk0 : 0<k := by linarith
  have scale (s j : ℕ) : H (s+j)≤k^j*H s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (hg (s+j)).trans (mul_le_mul_of_nonneg_left ih hk0.le)
      simpa [Nat.add_assoc,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h
  let U := max (1/(1-c)) ((max R (H 0))*k^(J+1))
  have hc1 := sub_pos.mpr hc
  have base : 1/(1-c)≤U := le_max_left _ _
  have far : max R (H 0)*k^(J+1)≤U := le_max_right _ _
  refine ⟨U,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hshort : n≤J+1
    · have mH : H n≤k^n*H 0 := by simpa using scale 0 n
      exact mH.trans ((mul_le_mul (pow_le_pow_right₀ hk hshort) (le_max_right R _) init.le
        (pow_nonneg hk0.le _)).trans (by simpa [mul_comm] using far))
    · let s := n-(J+1)
      have ns : s+J+1=n := by dsimp [s];omega
      by_cases whole : ∀ i≤J,R≤H (s+i)
      · have hweak := plateau s whole
        rw [ns] at hweak
        have hprev := ih (s+J) (by omega)
        have hfactor := (div_le_iff₀ hc1).1 base
        nlinarith only [hweak,hfactor,mul_le_mul_of_nonneg_left hprev hc0]
      · push Not at whole
        obtain ⟨i,hij,hbad⟩ := whole
        let d := J+1-i
        have h := scale (s+i) d
        rw [show s+i+d=n by dsimp [d];omega] at h
        have hd : d≤J+1 := Nat.sub_le ..
        have hb : H (s+i)≤max R (H 0) := hbad.le.trans (le_max_left _ _)
        have hM : 0≤max R (H 0) := hR.le.trans (le_max_left _ _)
        apply h.trans
        apply le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hk0.le _))
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hd) hM).trans (by simpa [mul_comm] using far)

theorem bounded_subcritical {b g : ℝ} (hb : 0<b) (hg : 0<g) (hg1 : g<1)
    {y : ℕ → ℝ} (h0 : 0<y 0) (h1 : 0<y 1) (h2 : 0<y 2)
    (orb : ∀ n,y (n+3)=step b g (y n) (y (n+1)) (y (n+2))) :
    BddAbove (Set.range y) := by
  have hy (n : ℕ) : 0<y n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | n+3 =>
        rw [orb]
        exact div_pos (add_pos (mul_pos hg (ih _ (by omega))) (ih _ (by omega)))
          (add_pos (mul_pos hb (ih _ (by omega))) (ih _ (by omega)))
  obtain ⟨m0,hm0,hlower⟩ := lower_bound hb hg hg1.le hy orb
  let a := g/(b+1)
  let θ := a+(1-g)/2
  have hD : 0<b+1 := by linarith
  have ha : 0<a := div_pos hg hD
  have hat : a<θ := by dsimp [θ];linarith
  have ht : 0<θ := ha.trans hat
  let R := 1+2*b*θ/(1-g)
  have hgap0 : 0<1-g := by linarith
  have hR : 0<R := by dsimp [R];positivity
  have hRatio : b/R*θ < (1-g)/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hR]
    dsimp [R];field_simp; linarith only [hgap0]
  have hgap : b*g+(1+b/R)*((b+1)*θ)<b+1 := by
    have hA : (b+1)*a=g := by dsimp [a];field_simp
    have hh := mul_lt_mul_of_pos_left hRatio hD
    change _ < _ at hh
    have hT : (b+1)*θ=g+(b+1)*(1-g)/2 := by dsimp [θ];nlinarith only [hA]
    nlinarith only [hT,hh]
  let m := min m0 θ
  have hm : 0<m := lt_min hm0 ht
  have hl (n : ℕ) : m≤y n := (min_le_left ..).trans (hlower n)
  let c := g/((b+1)*θ)
  have hc0 : 0<c := div_pos hg (mul_pos hD ht)
  have hc : c<1 := (div_lt_one (mul_pos hD ht)).2 (by
    have h := (div_lt_iff₀ hD).1 hat; linarith only [h])
  let k := 1+1/m+g/((b+1)*m)
  have hk : 1≤k := by dsimp [k]; linarith [one_div_pos.mpr hm,div_pos hg (mul_pos hD hm)]
  have phase (i : ℕ) : ∃ U : ℝ, ∀ n, y (2*n+i+1)≤U := by
    let L := fun n => y (2*n+i)
    let H := fun n => y (2*n+i+1)
    have hL (n : ℕ) : L (n+2)=step b g (H n) (L (n+1)) (H (n+1)) := by
      dsimp [L,H]
      rw [show 2*(n+2)+i=(2*n+i+1)+3 by omega,orb]
      rw [show 2*(n+1)+i=2*n+i+1+1 by omega,show 2*n+i+1+1+1=2*n+i+1+2 by omega]
    have hH (n : ℕ) : H (n+1)=step b g (L n) (H n) (L (n+1)) := by
      dsimp [L,H]
      rw [show 2*(n+1)+i+1=(2*n+i)+3 by omega,orb,show 2*(n+1)+i=2*n+i+2 by omega]
    have hL0 (n : ℕ) : m≤L n := hl _
    have hH0 (n : ℕ) : m≤H n := hl _
    have hHpos (n : ℕ) : 0<H n := hy _
    obtain ⟨J,hJ⟩ := finite_warmup hb hg hR ht hm (min_le_right ..) hgap hL0 hH hL
    apply from_windows (J := 2*J) hR hk hc0.le hc _ (hHpos 0)
    · intro s high
      obtain ⟨hx,hz⟩ := hJ s high
      rw [hH]
      exact high_upper hb hg ht hx hz (hHpos _)
    · intro n
      rw [hH]
      apply (high_upper hb hg hm (hL0 n) (hL0 (n+1)) (hHpos n)).trans
      have hn : 1≤H n/m := (one_le_div hm).2 (hH0 n)
      dsimp [k];nlinarith only [hn,(hHpos n).le,show H n/m=(1/m)*H n by ring]
  obtain ⟨U,hu⟩ := phase 0
  obtain ⟨W,hw⟩ := phase 1
  refine ⟨max (y 0) (max U W),?_⟩;rintro _ ⟨n,rfl⟩
  rcases n with _|j
  · exact le_max_left ..
  · rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have hx := hu (j/2)
      rw [show 2*(j/2)+0+1=j+1 by omega] at hx
      exact hx.trans ((le_max_left U W).trans (le_max_right ..))
    · have hx := hw (j/2)
      rw [show 2*(j/2)+1+1=j+1 by omega] at hx
      exact hx.trans ((le_max_right U W).trans (le_max_right ..))

end PositiveBounds
