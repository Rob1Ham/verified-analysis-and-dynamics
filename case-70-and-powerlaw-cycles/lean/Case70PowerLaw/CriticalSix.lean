import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Critical Six-Cycle Convergence via Signed Logarithmic Defect (`α C² = 1`)

Establishes monotone defect contraction and residue-class convergence modulo six for positive
solutions of the normalized critical recurrence `x (n+3) = (q + x (n+2)) / (x (n+1) + q * x n)`
(`q > 0`) and its unnormalized counterpart `z (n+3) = (α + z (n+2)) / (C * z (n+1) + z n)`
(`α * C^2 = 1`).
-/

open Filter Topology
noncomputable section
namespace CriticalSix

def defect (a b c : ℝ) := Real.log a - Real.log b + Real.log c

/-- The next multiplicative defect lies between one and the reciprocal
of the present defect, including equality when the defect vanishes. -/
theorem one_step {a b c q : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hq : 0<q) :
    let d := (q+c)/(b+q*a)
    (0≤defect a b c → -defect a b c ≤ defect b c d ∧ defect b c d≤0) ∧
    (defect a b c≤0 → 0≤defect b c d ∧ defect b c d≤ -defect a b c) := by
  let r := a*c/b
  let t := (q+c)/(c+q*r)
  have hr : 0<r := by dsimp [r]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hden : 0<b+q*a := by positivity
  have hden' : 0<c+q*r := by positivity
  have h1 : defect a b c = Real.log r := by
    simp [defect,r,Real.log_div (mul_ne_zero ha.ne' hc.ne') hb.ne',
      Real.log_mul ha.ne' hc.ne']; ring
  have h2 : defect b c ((q+c)/(b+q*a)) = Real.log t := by
    have id : b*((q+c)/(b+q*a))/c=t := by
      dsimp [t,r]; field_simp
    rw [← id, Real.log_div (by positivity) hc.ne',Real.log_mul hb.ne' (by positivity)]
    unfold defect; ring
  dsimp only
  rw [h1,h2,← Real.log_inv]
  constructor
  · intro h
    have hR := (Real.log_nonneg_iff hr).1 h
    have hL : r⁻¹≤t := by
      rw [inv_eq_one_div,div_le_div_iff₀ hr hden']; nlinarith [mul_le_mul_of_nonneg_right hR hc.le]
    have hU : t≤1 := by
      apply (div_le_one hden').2; nlinarith [mul_le_mul_of_nonneg_left hR hq.le]
    exact ⟨Real.log_le_log (inv_pos.mpr hr) hL, Real.log_nonpos ht.le hU⟩
  · intro h
    have hR := (Real.log_nonpos_iff hr.le).1 h
    have hL : 1≤t := by
      apply (one_le_div hden').2; nlinarith [mul_le_mul_of_nonneg_left hR hq.le]
    have hU : t≤r⁻¹ := by
      rw [inv_eq_one_div,div_le_div_iff₀ hden' hr]; nlinarith [mul_le_mul_of_nonneg_right hR hc.le]
    exact ⟨Real.log_nonneg hL,Real.log_le_log ht hU⟩

/-- Telescoping three-step increments between consecutive drops of s. -/
theorem three_limits {u s : ℕ → ℝ} (nonneg : ∀ n,0≤s n) (decr : Antitone s)
    (rec : ∀ n, u (n+3)-u n=s (n+1)-s n) (i : ℕ) :
    ∃ L : ℝ, Tendsto (fun k : ℕ => u (3*k+i)) atTop (𝓝 L) := by
  have hU : Antitone (fun k : ℕ => u (3*k+i)) := by
    apply antitone_nat_of_succ_le
    intro k
    change u (3*(k+1)+i) ≤ u (3*k+i)
    rw [show 3*(k+1)+i=3*k+i+3 by omega]
    linarith [rec (3*k+i),decr (show 3*k+i≤3*k+i+1 by omega)]
  have hV : Monotone (fun k : ℕ => u (3*k+i)-s (3*k+i)) := by
    apply monotone_nat_of_le_succ
    intro k
    change u (3*k+i)-s (3*k+i) ≤ u (3*(k+1)+i)-s (3*(k+1)+i)
    rw [show 3*(k+1)+i=3*k+i+3 by omega]
    linarith [rec (3*k+i),decr (show 3*k+i+1≤3*k+i+3 by omega)]
  have bound : BddBelow (Set.range (fun k : ℕ => u (3*k+i))) := by
    refine ⟨u i-s i,?_⟩; rintro _ ⟨k,rfl⟩
    have hb := hV (Nat.zero_le k)
    simp only [Nat.mul_zero,zero_add] at hb
    linarith [nonneg (3*k+i)]
  exact ⟨_,tendsto_atTop_ciInf hU bound⟩

theorem sign_or (n : ℕ) : (-1:ℝ)^n=1 ∨ (-1:ℝ)^n= -1 := by
  induction n with
  | zero => simp
  | succ n ih => rcases ih with h|h <;> simp [pow_succ,h]

theorem six_limits {q : ℝ} (hq : 0<q) {x : ℕ → ℝ} (hx : ∀ n,0<x n)
    (h : ∀ n, x (n+3)=(q+x (n+2))/(x (n+1)+q*x n)) (i : ℕ) :
    ∃ L : ℝ, 0<L ∧ Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 L) := by
  let d := fun n => defect (x n) (x (n+1)) (x (n+2))
  let initial : ℝ := if 0≤d 0 then 1 else -1
  let e := fun n : ℕ => initial*(-1:ℝ)^n
  let s := fun n => e n*d n
  let u := fun n => e n*Real.log (x n)
  have eSign (n : ℕ) : e n=1 ∨ e n= -1 := by
    by_cases hd : 0≤d 0 <;> rcases sign_or n with hh|hh <;> simp [e,initial,hh,hd]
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
    | zero => simp [s,e,initial]; split_ifs <;> linarith
    | succ n ih => exact (next n ih).1
  have sm : Antitone s := antitone_nat_of_succ_le (fun n => (next n (hS n)).2)
  have sum (n : ℕ) : s n=u n+u (n+1)+u (n+2) := by
    simp only [u,s,d,defect,show n+2=(n+1)+1 by omega,esucc,neg_neg]; ring
  have inc (n : ℕ) : u (n+3)-u n=s (n+1)-s n := by
    rw [sum n,sum (n+1)]; ring
  obtain ⟨v,hv⟩ := three_limits hS sm inc i
  have hEven : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b,fun k hk => by omega⟩)
  have hsub := ((hv.comp hEven).const_mul (e i)).rexp
  refine ⟨Real.exp (e i*v),Real.exp_pos _,?_⟩
  apply hsub.congr'
  filter_upwards with k
  have hi : e (3*(2*k)+i)=e i := by
    norm_num [e,pow_add,pow_mul]
  have ei : e i*e i=1 := by rcases eSign i with hh|hh <;> simp [hh]
  change Real.exp (e i*(e (3*(2*k)+i)*Real.log (x (3*(2*k)+i)))) = x (6*k+i)
  rw [hi,← mul_assoc,ei,one_mul,Real.exp_log (hx _),show 3*(2*k)+i=6*k+i by omega]

theorem critical_orbit {α C : ℝ} (hC : 0<C) (crit : α*C^2=1)
    {z : ℕ → ℝ} (h0 : 0<z 0) (h1 : 0<z 1) (h2 : 0<z 2)
    (orb : ∀ n, z (n+3)=(α+z (n+2))/(C*z (n+1)+z n)) :
    BddAbove (Set.range z) ∧ ∃ L : ℕ → ℝ, (∀ i, 0<L i) ∧
      (∀ i, Tendsto (fun k : ℕ => z (6*k+i)) atTop (𝓝 (L i))) ∧
      (∀ i,L (i+6)=L i) ∧
      (∀ i,L (i+3)=(α+L (i+2))/(C*L (i+1)+L i)) := by
  have hα : 0<α := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg C)]
  have hz (n : ℕ) : 0<z n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | n+3 => rw [orb]; exact div_pos (add_pos hα (ih _ (by omega))) (add_pos (mul_pos hC (ih _ (by omega))) (ih _ (by omega)))
  let x := fun n => C*z n
  have hx (n : ℕ) : 0<x n := mul_pos hC (hz n)
  have hn (n : ℕ) : x (n+3)=(C⁻¹+x (n+2))/(x (n+1)+C⁻¹*x n) := by
    dsimp [x]; rw [orb,inv_mul_cancel_left₀ hC.ne']
    field_simp [hC.ne', (add_pos (mul_pos hC (hz (n+1))) (hz n)).ne']; linear_combination crit
  choose U hU hLim using six_limits (inv_pos.mpr hC) hx hn
  let L := fun i => U i/C
  have hL (i : ℕ) : 0<L i := div_pos (hU _) hC
  have lim (i : ℕ) : Tendsto (fun k : ℕ => z (6*k+i)) atTop (𝓝 (L i)) := by
    apply ((hLim i).div_const C).congr
    intro k; dsimp [x]; field_simp
  have hb (i : Fin 6) : BddAbove (Set.range (fun k : ℕ => z (6*k+(i:ℕ)))) := (lim i).bddAbove_range
  choose M hM using hb
  have hbound : BddAbove (Set.range z) := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty M,?_⟩
    rintro _ ⟨n,rfl⟩
    let i : Fin 6 := ⟨n%6, Nat.mod_lt _ (by decide)⟩
    apply le_trans _ (Finset.le_sup' M (Finset.mem_univ i))
    apply hM i
    exact ⟨n/6, congrArg z (Nat.div_add_mod n 6)⟩
  refine ⟨hbound,L,hL,lim,?_,?_⟩
  · intro i
    have h := (tendsto_add_atTop_iff_nat 1).2 (lim i)
    apply tendsto_nhds_unique (lim (i+6))
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm 6 i] using h
  · intro i
    have hd : C*L (i+1)+L i≠0 := (add_pos (mul_pos hC (hL _)) (hL _)).ne'
    have hr := ((lim (i+2)).const_add α).div (((lim (i+1)).const_mul C).add (lim i)) hd
    apply tendsto_nhds_unique (lim (i+3))
    apply hr.congr
    intro k; simpa only [Pi.div_apply,Nat.add_assoc] using (orb (6*k+i)).symm

/-- During a nonzero defect the reciprocal distortion contracts strictly. -/
theorem strict_defect {a b c q : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hq : 0<q)
    (hn : a*c≠b) :
    |defect b c ((q+c)/(b+q*a))| < |defect a b c| := by
  let r := a*c/b
  let t := (q+c)/(c+q*r)
  have hr : 0<r := by dsimp [r];positivity
  have ht : 0<t := by dsimp [t];positivity
  have hd : 0<c+q*r := by positivity
  have h1 : defect a b c=Real.log r := by
    simp [defect,r,Real.log_div (mul_ne_zero ha.ne' hc.ne') hb.ne',Real.log_mul ha.ne' hc.ne'];ring
  have h2 : defect b c ((q+c)/(b+q*a))=Real.log t := by
    have hi : b*((q+c)/(b+q*a))/c=t := by dsimp [t,r];field_simp
    rw [←hi,Real.log_div (by positivity) hc.ne',Real.log_mul hb.ne' (by positivity)]
    unfold defect;ring
  rw [h1,h2]
  rcases lt_or_gt_of_ne hn with hh|hh
  · have hR : r<1 := (div_lt_one hb).2 hh
    have ht1 : 1≤t := by apply (one_le_div hd).2; nlinarith [mul_le_mul_of_nonneg_left hR.le hq.le]
    have hU : t<r⁻¹ := by
      rw [inv_eq_one_div,div_lt_div_iff₀ hd hr]
      nlinarith [mul_lt_mul_of_pos_right hR hc]
    rw [abs_of_nonneg (Real.log_nonneg ht1),abs_of_nonpos (Real.log_nonpos hr.le hR.le),←Real.log_inv]
    exact Real.log_lt_log ht hU
  · have hR : 1<r := (one_lt_div hb).2 hh
    have ht1 : t≤1 := by apply (div_le_one hd).2; nlinarith [mul_le_mul_of_nonneg_left hR.le hq.le]
    have hL : r⁻¹<t := by
      rw [inv_eq_one_div,div_lt_div_iff₀ hr hd]; nlinarith [mul_lt_mul_of_pos_right hR hc]
    rw [abs_of_nonpos (Real.log_nonpos ht.le ht1),abs_of_nonneg (Real.log_nonneg hR.le)]
    have hlog := Real.log_lt_log (inv_pos.mpr hr) hL
    rw [Real.log_inv] at hlog;linarith

theorem periodic_shape {x : ℕ → ℝ} {q : ℝ} (hq : 0<q) (hx : ∀ n,0<x n)
    (orb : ∀ n,x (n+3)=(q+x (n+2))/(x (n+1)+q*x n))
    (per : ∀ n,x (n+6)=x n) :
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
    have hback := hdec (show n+1≤n+6 by omega)
    have he : d (n+6)=d n := by
      dsimp [d];rw [per n,show n+6+1=(n+1)+6 by omega,per,show n+6+2=(n+2)+6 by omega,per]
    change |d (n+6)|≤|d (n+1)| at hback
    rw [he] at hback; exact (not_lt_of_ge hback) hs
  refine ⟨zero,?_⟩
  rw [orb,←zero,inv_eq_one_div]
  apply (div_eq_div_iff (add_pos (mul_pos (hx n) (hx (n+2))) (mul_pos hq (hx n))).ne' (hx _).ne').2
  ring

end CriticalSix
