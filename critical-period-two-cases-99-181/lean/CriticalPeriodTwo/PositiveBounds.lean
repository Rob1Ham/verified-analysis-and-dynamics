import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
open Filter Topology
namespace PositiveBounds

def step (b g a h z : ℝ) := (g*h+a)/(b*z+a)

theorem adjacent {b g s a h z : ℝ} (hb : 0<b) (hg : 0<g)
    (ha : 0<a) (hh : 0<h) (hz : 0<z) (hs : s≤1) (hbs : b*s≤g) (hadj : s≤h+z) :
    s≤z+step b g a h z := by
  have hden : 0<b*z+a := by positivity
  by_cases hsz : s≤z
  · linarith only [hsz,show 0<step b g a h z from div_pos (by positivity) hden]
  · have hc : b*z≤g := le_trans (mul_le_mul_of_nonneg_left (le_of_not_ge hsz) hb.le) hbs
    have hdiff : 0≤s-z := by linarith
    suffices hl : s-z ≤ step b g a h z by linarith
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_right hc hdiff,
      mul_le_mul_of_nonneg_left (show s-z≤h by linarith) hg.le,
      mul_le_mul_of_nonneg_right (show s-z≤1 by linarith) ha.le]

theorem persist_step {b g s m a h z : ℝ} (hb : 0<b) (hg : 0<g)
    (hm : 0<m) (ha : m≤a) (hh : 0<h) (hz : m≤z) (adj : s≤h+z)
    (hrm : m≤(1-b*g/(b+1))/2)
    (small : b*m≤s*min ((1-b*g/(b+1))/2) g) :
    m≤step b g h z (step b g a h z) := by
  let r := 1-b*g/(b+1)
  let t := min (r/2) g
  have hta : t≤r/2 := min_le_left _ _
  have htg : t≤g := min_le_right _ _
  have ht : 0≤t := le_min (by change 0≤(1-b*g/(b+1))/2; linarith) hg.le
  have hden : 0<b*z+a := by nlinarith [mul_pos hb (lt_of_lt_of_le hm hz)]
  have hB : 0<b+1 := by linarith
  have hmin : (b+1)*m≤b*z+a := by nlinarith only [mul_le_mul_of_nonneg_left hz hb.le,ha]
  have hfrac : m*step b g a h z ≤ g*h/(b+1)+m := by
    unfold step; rw [mul_div_assoc']
    apply (div_le_iff₀ hden).2
    have h0 := mul_le_mul_of_nonneg_left hmin (div_nonneg (mul_nonneg hg.le hh.le) hB.le)
    have h1 : g*h/(b+1)*((b+1)*m)=m*(g*h) := by field_simp
    have h2 := mul_nonneg (mul_nonneg hm.le hb.le) (lt_of_lt_of_le hm hz).le
    nlinarith only [h0,h1,h2]
  have hnew : 0<step b g a h z := div_pos (by linarith [mul_pos hg hh]) hden
  apply (le_div_iff₀ (show 0<b*step b g a h z+h by positivity)).2
  have ht1 := mul_le_mul_of_nonneg_left adj ht
  have ht2 := mul_le_mul_of_nonneg_right (show t≤r-m by change m≤r/2 at hrm; linarith) hh.le
  have ht3 := mul_le_mul_of_nonneg_right htg (lt_of_lt_of_le hm hz).le
  have hhF := mul_le_mul_of_nonneg_left hfrac hb.le
  have heq : r*h+b*(g*h/(b+1))=h := by dsimp [r];ring
  change b*m≤s*t at small
  nlinarith only [ht1,ht2,ht3,small,hhF,heq]

theorem lower_bound {b g : ℝ} (hb : 0<b) (hg : 0<g) (hg1 : g≤1)
    {y : ℕ → ℝ} (hy : ∀ n,0<y n)
    (orb : ∀ n,y (n+3)=step b g (y n) (y (n+1)) (y (n+2))) :
    ∃ m : ℝ, 0<m ∧ ∀ n,m≤y n := by
  let s := min (min 1 (g/b)) (min (y 0+y 1) (y 1+y 2))
  have hs : 0<s := lt_min (lt_min zero_lt_one (div_pos hg hb)) (lt_min (add_pos (hy 0) (hy 1)) (add_pos (hy 1) (hy 2)))
  have s1 : s≤1 := (min_le_left ..).trans (min_le_left ..)
  have s2 : b*s≤g := by
    have h : s≤g/b := (min_le_left ..).trans (min_le_right ..)
    linarith only [(le_div_iff₀ hb).1 h]
  have sums (n : ℕ) : s≤y n+y (n+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact (min_le_right ..).trans (min_le_left ..)
      | 1 => exact (min_le_right ..).trans (min_le_right ..)
      | n+2 => rw [orb n]; exact adjacent hb hg (hy n) (hy (n+1)) (hy (n+2)) s1 s2 (ih (n+1) (by omega))
  let r := 1-b*g/(b+1)
  have hr : 0<r := by
    apply sub_pos.mpr ((div_lt_one (by linarith : 0<b+1)).2 ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hg1 hb.le]
  let t := min (r/2) g
  have ht : 0<t := lt_min (by positivity) hg
  let a := min (min (y 0) (y 1)) (min (y 2) (y 3))
  let m := min a (min (r/2) (s*t/b))
  have ma : m≤a := min_le_left ..; have mrest : m≤min (r/2) (s*t/b) := min_le_right ..
  have hm : 0<m := lt_min (lt_min (lt_min (hy 0) (hy 1)) (lt_min (hy 2) (hy 3))) (lt_min (by positivity) (div_pos (mul_pos hs ht) hb))
  refine ⟨m,hm,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact (ma.trans (min_le_left ..)).trans (min_le_left ..)
    | 1 => exact (ma.trans (min_le_left ..)).trans (min_le_right ..)
    | 2 => exact (ma.trans (min_le_right ..)).trans (min_le_left ..)
    | 3 => exact (ma.trans (min_le_right ..)).trans (min_le_right ..)
    | n+4 =>
      rw [show n+4=(n+1)+3 by omega,orb,orb n]
      apply persist_step hb hg hm (ih n (by omega)) (hy (n+1)) (ih (n+2) (by omega))
        (sums (n+1)) (mrest.trans (min_le_left ..))
      linarith only [(le_div_iff₀ hb).1 (mrest.trans (min_le_right ..))]

end PositiveBounds
