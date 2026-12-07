import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
open Finset
namespace HallSigns

abbrev History (n : ℕ) := Fin n → Bool

private theorem sum_children {n : ℕ} (f : History (n+1) → ℝ) :
    ∑ w,f w = ∑ w : History n,(f (Fin.cons false w)+f (Fin.cons true w)) := by
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f
  rw [←he,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fin.consEquiv_apply,Finset.sum_add_distrib]
  ring

/-- An atom mass p(s) of an observed Boolean history may split at the next
observation with bias at most e p(s). For any event, its probability differs
from the fair product-law probability by at most n e after n observations. -/
theorem fair_comparison (p : (n : ℕ) → History n → ℝ) (N : ℕ) (e : ℝ)
    (initial : ∀ w,p 0 w=1) (nonneg : ∀ n≤N,∀ w,0≤p n w)
    (split : ∀ n<N,∀ w,p (n+1) (Fin.cons false w)+p (n+1) (Fin.cons true w)=p n w)
    (bias : ∀ n<N,∀ w, |p (n+1) (Fin.cons true w)-p n w/2|≤e*p n w)
    (event : Finset (History N)) :
    ∑ w∈event,p N w ≤ event.card/(2:ℝ)^N + N*e := by
  classical
  have mass (n : ℕ) (hn : n≤N) : ∑ w,p n w=1 := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      rw [sum_children]
      simp_rw [split n (by omega)]
      exact ih (by omega)
  have step (n : ℕ) (hn : n≤N) (f : History n → ℝ) (hf : ∀ w,0≤f w ∧ f w≤1) :
      ∑ w,p n w*f w ≤ (∑ w,f w)/2^n+n*e := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      let g := fun w : History n => (f (Fin.cons false w)+f (Fin.cons true w))/2
      have hg (w) : 0≤g w ∧ g w≤1 := by
        dsimp [g];constructor <;> linarith [(hf (Fin.cons false w)).1,(hf (Fin.cons true w)).1,
          (hf (Fin.cons false w)).2,(hf (Fin.cons true w)).2]
      have hprev := ih (by omega) g hg
      have local_bound (w : History n) :
          p (n+1) (Fin.cons false w)*f (Fin.cons false w)+p (n+1) (Fin.cons true w)*f (Fin.cons true w)
          ≤ p n w*g w+e*p n w := by
        let b := p (n+1) (Fin.cons true w)-p n w/2
        have hb := bias n (by omega) w
        have hd : |f (Fin.cons true w)-f (Fin.cons false w)|≤1 := by
          apply abs_le.mpr;constructor <;> linarith [(hf (Fin.cons false w)).1,(hf (Fin.cons true w)).1,
            (hf (Fin.cons false w)).2,(hf (Fin.cons true w)).2]
        have mul : b*(f (Fin.cons true w)-f (Fin.cons false w))≤e*p n w := by
          apply (le_abs_self _).trans;rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hd (abs_nonneg b)).trans (by simpa [b] using hb)
        have sp := split n (by omega) w
        dsimp [b,g] at *
        nlinarith only [mul,congrArg (fun z : ℝ => z * f (Fin.cons false w)) sp]
      rw [sum_children,sum_children f]
      have bsum := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => local_bound w)
      have split_error : (∑ i, (p n i*g i + e*p n i))=(∑ i,p n i*g i)+e := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,mass n (by omega),mul_one]
      rw [split_error] at bsum
      apply bsum.trans
      have gf : (∑ w,g w) = (∑ w : History n, (f (Fin.cons false w)+f (Fin.cons true w)))/2 := by
        simp [g,Finset.sum_div]
      rw [gf,div_div,mul_comm (2:ℝ) (2^n)] at hprev
      rw [pow_succ,Nat.cast_succ]
      linarith only [hprev]
  let f := fun w : History N => if w∈event then (1:ℝ) else 0
  have hh := step N le_rfl f (by intro w;dsimp [f];split <;> norm_num)
  simpa [f,Finset.sum_ite_mem] using hh

end HallSigns
