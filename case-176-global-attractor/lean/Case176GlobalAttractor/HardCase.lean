import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polynomial certificates for the hard case of the small-`l` lower bound

Each theorem below states that one explicit polynomial `G l β p q` is non-negative on a
box of the variables `l, β` and under the side conditions `p, q ≥ 0`, `σ ≥ 0`, `τ ≥ 0`.
The proof is a Handelman-type certificate: `G` is written (checked by `ring`) as a sum of
products of the constraint polynomials with non-negative rational coefficients.
The certificates were found by linear programming (verified mechanically in `checks/verify_case_176.py`) and are
verified here exactly; no floating point enters the proof.

Variables: `u = l + p`, `v = 1 + q` (so `p = u - l ≥ 0`, `q = v - 1 ≥ 0`),
`σ = 2 - β + β u - 2 l v`, `τ = 2 + β (v - 1) - 2 u`.
-/

namespace Case176GlobalAttractor

/-- The polynomial `G = Num - (11/10) l Den` of the hard case. -/
noncomputable def hardG (l β p q : ℝ) : ℝ :=
  (2 + (1 + q)) * (2 * (1 + q) + (l + p)) * (2 * (l + p) + l) + 2 * β * (1 - (1 + q)) * (2 * (l + p) + l) + β ^ 2 * (2 + β * q - 2 * (l + p)) - 11 / 10 * l * ((2 * (1 + q) + (l + p)) * (2 * (2 - β + β * (1 + q) + l) + (1 + q) * (2 * (l + p) + l)))

/-- Certificate piece 1: `0 ≤ l ≤ 1/2`, `0 ≤ β ≤ 1`; 55 terms. -/
theorem hardG_nonneg_1 {l β p q : ℝ}
    (hl : 0 ≤ l) (hlam : 0 ≤ ((1/2:ℝ) - l)) (hb : 0 ≤ β) (hg : 0 ≤ ((1:ℝ) - β))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ (2 - β + β * (l + p) - 2 * l * (1 + q))) (ht : 0 ≤ (2 + β * q - 2 * (l + p))) :
    0 ≤ hardG l β p q := by
  have key : hardG l β p q =
      (26879/3760:ℝ) * (p) +
      (1627/470:ℝ) * (l * ((1/2:ℝ) - l)) +
      (18/5:ℝ) * (l * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (18241/3760:ℝ) * (((1:ℝ) - β) * p) +
      (3417/3760:ℝ) * (p * p) +
      (8583/940:ℝ) * (p * q) +
      (911/470:ℝ) * (l * l * ((1/2:ℝ) - l)) +
      (33/20:ℝ) * (l * l * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (123/940:ℝ) * (l * l * (2 + β * q - 2 * (l + p))) +
      (911/470:ℝ) * (l * ((1/2:ℝ) - l) * p) +
      (4143/1880:ℝ) * (l * β * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (28091/3760:ℝ) * (l * ((1:ℝ) - β) * q) +
      (11/4:ℝ) * (l * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (553/940:ℝ) * (l * q * q) +
      (33/10:ℝ) * (l * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (2/5:ℝ) * (l * q * (2 + β * q - 2 * (l + p))) +
      (117/235:ℝ) * (β * β * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (118/235:ℝ) * (β * β * (2 + β * q - 2 * (l + p))) +
      (2821/7520:ℝ) * (β * ((1:ℝ) - β) * p) +
      (4143/1880:ℝ) * (β * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (10871/3760:ℝ) * (((1:ℝ) - β) * p * p) +
      (51/20:ℝ) * (((1:ℝ) - β) * p * q) +
      (11/10:ℝ) * (p * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (6777/1880:ℝ) * (p * q * q) +
      (203/94:ℝ) * (p * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (33/40:ℝ) * (l * l * β * (2 + β * q - 2 * (l + p))) +
      (525/752:ℝ) * (l * β * β * (2 + β * q - 2 * (l + p))) +
      (11/8:ℝ) * (l * β * p * (2 + β * q - 2 * (l + p))) +
      (115/188:ℝ) * (l * β * q * (2 + β * q - 2 * (l + p))) +
      (62/47:ℝ) * (l * ((1:ℝ) - β) * p * q) +
      (5087/940:ℝ) * (l * ((1:ℝ) - β) * q * q) +
      (779/940:ℝ) * (((1/2:ℝ) - l) * β * β * p) +
      (19/235:ℝ) * (((1/2:ℝ) - l) * p * q * q) +
      (11/320:ℝ) * (β * β * β * β) +
      (11/160:ℝ) * (β * β * β * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (271/1504:ℝ) * (β * β * β * (2 + β * q - 2 * (l + p))) +
      (11/16:ℝ) * (β * β * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (10871/3760:ℝ) * (β * ((1:ℝ) - β) * p * p) +
      (11/20:ℝ) * (β * p * p * (2 + β * q - 2 * (l + p))) +
      (667/1880:ℝ) * (β * p * q * (2 + β * q - 2 * (l + p))) +
      (2:ℝ) * (((1:ℝ) - β) * p * p * q) +
      (667/1880:ℝ) * (((1:ℝ) - β) * p * q * q) +
      (33/40:ℝ) * (l * ((1/2:ℝ) - l) * β * β * q) +
      (253/1880:ℝ) * (l * β * β * β * (2 + β * q - 2 * (l + p))) +
      (115/188:ℝ) * (l * β * ((1:ℝ) - β) * q * q) +
      (1237/3760:ℝ) * (l * ((1:ℝ) - β) * ((1:ℝ) - β) * ((1:ℝ) - β) * q) +
      (253/1880:ℝ) * (l * ((1:ℝ) - β) * ((1:ℝ) - β) * ((1:ℝ) - β) * (2 + β * q - 2 * (l + p))) +
      (11/160:ℝ) * (((1/2:ℝ) - l) * β * β * β * β) +
      (11/16:ℝ) * (((1/2:ℝ) - l) * β * β * β * p) +
      (2389/3760:ℝ) * (((1/2:ℝ) - l) * β * β * β * q) +
      (271/1504:ℝ) * (β * β * β * ((1:ℝ) - β) * q) +
      (11/16:ℝ) * (β * β * ((1:ℝ) - β) * p * p) +
      (11/160:ℝ) * (β * ((1:ℝ) - β) * ((1:ℝ) - β) * ((1:ℝ) - β) * p) +
      (11/20:ℝ) * (β * ((1:ℝ) - β) * p * p * q) +
      (667/1880:ℝ) * (β * ((1:ℝ) - β) * p * q * q) := by
    unfold hardG; ring
  rw [key]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hp)
        (mul_nonneg (by norm_num) (mul_nonneg hl hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg hl hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hg hp)))
        (mul_nonneg (by norm_num) (mul_nonneg hp hp)))
        (mul_nonneg (by norm_num) (mul_nonneg hp hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hl) hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hl) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hl) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hb) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hb) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hg) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hl) hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hb) hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hb) hp) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hb) hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hp) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hp) hp) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hp) hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hb) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl hb) hb) hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl hb) hg) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hg) hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hg) hg) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hb) hb)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hb) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hg) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hg) hg) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hp) hq) hq)))

/-- Certificate piece 2: `0 ≤ l ≤ 1/2`, `1 ≤ β ≤ 3/2`; 43 terms. -/
theorem hardG_nonneg_2 {l β p q : ℝ}
    (hl : 0 ≤ l) (hlam : 0 ≤ ((1/2:ℝ) - l)) (hb : 0 ≤ (β - (1:ℝ))) (hg : 0 ≤ ((3/2:ℝ) - β))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ (2 - β + β * (l + p) - 2 * l * (1 + q))) (ht : 0 ≤ (2 + β * q - 2 * (l + p))) :
    0 ≤ hardG l β p q := by
  have key : hardG l β p q =
      (1/20:ℝ) +
      (39/20:ℝ) * ((2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (2341/280:ℝ) * (l * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (221/560:ℝ) * (l * (2 + β * q - 2 * (l + p))) +
      (411/280:ℝ) * ((β - (1:ℝ)) * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (251/112:ℝ) * ((β - (1:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (10313/4400:ℝ) * (p * q) +
      (237/50:ℝ) * (p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (331/200:ℝ) * (p * (2 + β * q - 2 * (l + p))) +
      (1:ℝ) * (q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (11/2:ℝ) * (l * l * ((1/2:ℝ) - l)) +
      (143/70:ℝ) * (l * ((1/2:ℝ) - l) * p) +
      (2341/560:ℝ) * (l * (β - (1:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (30889/3080:ℝ) * (l * ((3/2:ℝ) - β) * q) +
      (396/175:ℝ) * (l * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (297/175:ℝ) * (l * p * (2 + β * q - 2 * (l + p))) +
      (1126/385:ℝ) * (l * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (263/385:ℝ) * (l * q * (2 + β * q - 2 * (l + p))) +
      (1263/350:ℝ) * (((1/2:ℝ) - l) * (β - (1:ℝ)) * p) +
      (3/35:ℝ) * (((1/2:ℝ) - l) * (β - (1:ℝ)) * q) +
      (971/560:ℝ) * ((β - (1:ℝ)) * (β - (1:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (961/280:ℝ) * ((β - (1:ℝ)) * ((3/2:ℝ) - β) * q) +
      (91/25:ℝ) * (((3/2:ℝ) - β) * p * p) +
      (891/200:ℝ) * (((3/2:ℝ) - β) * p * q) +
      (159/4400:ℝ) * (p * p * q) +
      (11/10:ℝ) * (p * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (33/40:ℝ) * (p * p * (2 + β * q - 2 * (l + p))) +
      (9107/4400:ℝ) * (p * q * q) +
      (11/5:ℝ) * (p * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (2831/2200:ℝ) * (p * q * (2 + β * q - 2 * (l + p))) +
      (33/10:ℝ) * (l * l * ((1/2:ℝ) - l) * q) +
      (1973/385:ℝ) * (l * l * ((3/2:ℝ) - β) * q) +
      (396/175:ℝ) * (l * ((1/2:ℝ) - l) * (β - (1:ℝ)) * p) +
      (341/350:ℝ) * (l * ((1/2:ℝ) - l) * p * q) +
      (289/385:ℝ) * (l * ((1/2:ℝ) - l) * q * q) +
      (1177/350:ℝ) * (l * ((3/2:ℝ) - β) * p * p) +
      (2481/275:ℝ) * (l * ((3/2:ℝ) - β) * p * q) +
      (1957/385:ℝ) * (l * ((3/2:ℝ) - β) * q * q) +
      (2341/560:ℝ) * (((1/2:ℝ) - l) * (β - (1:ℝ)) * (β - (1:ℝ)) * q) +
      (411/560:ℝ) * ((β - (1:ℝ)) * (β - (1:ℝ)) * ((3/2:ℝ) - β) * q) +
      (11/10:ℝ) * (((3/2:ℝ) - β) * p * p * p) +
      (121/40:ℝ) * (((3/2:ℝ) - β) * p * p * q) +
      (2831/2200:ℝ) * (((3/2:ℝ) - β) * p * q * q) := by
    unfold hardG; ring
  rw [key]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (by norm_num)
        (mul_nonneg (by norm_num) hs))
        (mul_nonneg (by norm_num) (mul_nonneg hl hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hl ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hb hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hb ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hp hq)))
        (mul_nonneg (by norm_num) (mul_nonneg hp hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hp ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hq hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hl) hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hp) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hb) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hl) hlam) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hl) hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hb) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hq) hq)))

/-- Certificate piece 3: `0 ≤ l ≤ 1/4`, `3/2 ≤ β ≤ 2`; 42 terms. -/
theorem hardG_nonneg_3 {l β p q : ℝ}
    (hl : 0 ≤ l) (hlam : 0 ≤ ((1/4:ℝ) - l)) (hb : 0 ≤ (β - (3/2:ℝ))) (hg : 0 ≤ ((2:ℝ) - β))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ (2 - β + β * (l + p) - 2 * l * (1 + q))) (ht : 0 ≤ (2 + β * q - 2 * (l + p))) :
    0 ≤ hardG l β p q := by
  have key : hardG l β p q =
      (27361/9100:ℝ) +
      (413/200:ℝ) * ((β - (3/2:ℝ))) +
      (3629/1040:ℝ) * (p) +
      (576841/291200:ℝ) * (q) +
      (81379/36400:ℝ) * ((2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (27333/145600:ℝ) * ((2 + β * q - 2 * (l + p))) +
      (28787/13650:ℝ) * (l * ((1/4:ℝ) - l)) +
      (9742/2275:ℝ) * (l * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (192463/109200:ℝ) * (l * (2 + β * q - 2 * (l + p))) +
      (224613/72800:ℝ) * ((β - (3/2:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (413/200:ℝ) * (p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (89/40:ℝ) * (q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (11/2:ℝ) * (l * l * ((1/4:ℝ) - l)) +
      (413/150:ℝ) * (l * ((1/4:ℝ) - l) * (β - (3/2:ℝ))) +
      (77/10:ℝ) * (l * ((1/4:ℝ) - l) * p) +
      (184923/18200:ℝ) * (l * ((1/4:ℝ) - l) * q) +
      (20869/27300:ℝ) * (l * (β - (3/2:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (2891/600:ℝ) * (l * ((2:ℝ) - β) * p) +
      (1756387/109200:ℝ) * (((1/4:ℝ) - l) * (β - (3/2:ℝ)) * q) +
      (319/480:ℝ) * (((1/4:ℝ) - l) * p * q) +
      (1:ℝ) * ((β - (3/2:ℝ)) * (β - (3/2:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (60377/218400:ℝ) * ((β - (3/2:ℝ)) * ((2:ℝ) - β) * q) +
      (281/200:ℝ) * (((2:ℝ) - β) * p * p) +
      (9011/1600:ℝ) * (((2:ℝ) - β) * p * q) +
      (22/25:ℝ) * (p * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (22/25:ℝ) * (p * p * (2 + β * q - 2 * (l + p))) +
      (119/160:ℝ) * (p * q * q) +
      (1829/1200:ℝ) * (p * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (1751/1200:ℝ) * (p * q * (2 + β * q - 2 * (l + p))) +
      (33/10:ℝ) * (l * l * ((1/4:ℝ) - l) * q) +
      (11/5:ℝ) * (l * ((1/4:ℝ) - l) * (β - (3/2:ℝ)) * q) +
      (11/2:ℝ) * (l * ((1/4:ℝ) - l) * p * q) +
      (33/5:ℝ) * (l * ((1/4:ℝ) - l) * q * q) +
      (22/5:ℝ) * (l * ((2:ℝ) - β) * q * q) +
      (20869/27300:ℝ) * (((1/4:ℝ) - l) * (β - (3/2:ℝ)) * (β - (3/2:ℝ)) * q) +
      (22/25:ℝ) * (((1/4:ℝ) - l) * (β - (3/2:ℝ)) * p * p) +
      (4469/1200:ℝ) * (((1/4:ℝ) - l) * (β - (3/2:ℝ)) * p * q) +
      (11/25:ℝ) * (((1/4:ℝ) - l) * p * p * q) +
      (811/600:ℝ) * (((1/4:ℝ) - l) * p * q * q) +
      (22/25:ℝ) * (((2:ℝ) - β) * p * p * p) +
      (577/240:ℝ) * (((2:ℝ) - β) * p * p * q) +
      (1751/1200:ℝ) * (((2:ℝ) - β) * p * q * q) := by
    unfold hardG; ring
  rw [key]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (by norm_num)
        (mul_nonneg (by norm_num) hb))
        (mul_nonneg (by norm_num) hp))
        (mul_nonneg (by norm_num) hq))
        (mul_nonneg (by norm_num) hs))
        (mul_nonneg (by norm_num) ht))
        (mul_nonneg (by norm_num) (mul_nonneg hl hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg hl hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hl ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hb ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hp hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hq hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hl) hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hb)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hg) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hl) hlam) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hg) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hp) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hq) hq)))

/-- Certificate piece 4: `1/4 ≤ l ≤ 2/5`, `3/2 ≤ β ≤ 2`; 55 terms. -/
theorem hardG_nonneg_4 {l β p q : ℝ}
    (hl : 0 ≤ (l - (1/4:ℝ))) (hlam : 0 ≤ ((2/5:ℝ) - l)) (hb : 0 ≤ (β - (3/2:ℝ))) (hg : 0 ≤ ((2:ℝ) - β))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ (2 - β + β * (l + p) - 2 * l * (1 + q))) (ht : 0 ≤ (2 + β * q - 2 * (l + p))) :
    0 ≤ hardG l β p q := by
  have key : hardG l β p q =
      (25899/8000:ℝ) +
      (2286/3125:ℝ) * ((β - (3/2:ℝ))) +
      (221427/200000:ℝ) * (q) +
      (40879/8000:ℝ) * ((2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (10883/1200:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l)) +
      (5693/2400:ℝ) * ((l - (1/4:ℝ)) * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (9263/16000:ℝ) * ((l - (1/4:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (39961/160000:ℝ) * (((2/5:ℝ) - l) * q) +
      (511457/100000:ℝ) * ((β - (3/2:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (1633641/320000:ℝ) * (((2:ℝ) - β) * q) +
      (3307/2000:ℝ) * (p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (27797/10000:ℝ) * (q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (757/3000:ℝ) * ((2 - β + β * (l + p) - 2 * l * (1 + q)) * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (11/2:ℝ) * ((l - (1/4:ℝ)) * (l - (1/4:ℝ)) * ((2/5:ℝ) - l)) +
      (1016/625:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l) * (β - (3/2:ℝ))) +
      (77/10:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l) * p) +
      (33309/2000:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l) * q) +
      (37219/120000:ℝ) * ((l - (1/4:ℝ)) * (β - (3/2:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (2286/625:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * p) +
      (378613/24000:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * q) +
      (2883/500:ℝ) * (((2/5:ℝ) - l) * p * q) +
      (1:ℝ) * ((β - (3/2:ℝ)) * (β - (3/2:ℝ)) * (2 + β * q - 2 * (l + p))) +
      (1610827/800000:ℝ) * ((β - (3/2:ℝ)) * ((2:ℝ) - β) * q) +
      (757/6000:ℝ) * ((β - (3/2:ℝ)) * (2 - β + β * (l + p) - 2 * l * (1 + q)) * (2 + β * q - 2 * (l + p))) +
      (188/125:ℝ) * (((2:ℝ) - β) * p * p) +
      (79753/10000:ℝ) * (((2:ℝ) - β) * p * q) +
      (1147/750:ℝ) * (((2:ℝ) - β) * q * q) +
      (22/25:ℝ) * (p * p * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (22/25:ℝ) * (p * p * (2 + β * q - 2 * (l + p))) +
      (164/75:ℝ) * (p * q * q) +
      (2/25:ℝ) * (p * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (8/375:ℝ) * (q * q * q) +
      (3/125:ℝ) * (q * (2 - β + β * (l + p) - 2 * l * (1 + q)) * (2 + β * q - 2 * (l + p))) +
      (33/10:ℝ) * ((l - (1/4:ℝ)) * (l - (1/4:ℝ)) * ((2/5:ℝ) - l) * q) +
      (2471/1500:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l) * (β - (3/2:ℝ)) * q) +
      (11/2:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l) * p * q) +
      (17081/2250:ℝ) * ((l - (1/4:ℝ)) * ((2/5:ℝ) - l) * q * q) +
      (64/1125:ℝ) * ((l - (1/4:ℝ)) * q * q * (2 + β * q - 2 * (l + p))) +
      (66731/120000:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * (β - (3/2:ℝ)) * q) +
      (22/25:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * p * p) +
      (2519/1500:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * p * q) +
      (5899/1500:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * q * q) +
      (11/25:ℝ) * (((2/5:ℝ) - l) * p * p * q) +
      (38/9:ℝ) * (((2/5:ℝ) - l) * p * q * q) +
      (3689/15000:ℝ) * ((β - (3/2:ℝ)) * ((2:ℝ) - β) * p * q) +
      (757/6000:ℝ) * ((β - (3/2:ℝ)) * ((2:ℝ) - β) * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (2/625:ℝ) * (((2:ℝ) - β) * ((2:ℝ) - β) * q * (2 + β * q - 2 * (l + p))) +
      (22/25:ℝ) * (((2:ℝ) - β) * p * p * p) +
      (114/125:ℝ) * (((2:ℝ) - β) * p * p * q) +
      (8/125:ℝ) * (((2:ℝ) - β) * p * q * q) +
      (1/75:ℝ) * (((2:ℝ) - β) * q * q * (2 - β + β * (l + p) - 2 * l * (1 + q))) +
      (4/375:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * (β - (3/2:ℝ)) * q * q) +
      (8/225:ℝ) * (((2/5:ℝ) - l) * (β - (3/2:ℝ)) * q * q * q) +
      (4/375:ℝ) * ((β - (3/2:ℝ)) * ((2:ℝ) - β) * p * q * q) +
      (2/625:ℝ) * (((2:ℝ) - β) * ((2:ℝ) - β) * ((2:ℝ) - β) * q * q) := by
    unfold hardG; ring
  rw [key]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (by norm_num)
        (mul_nonneg (by norm_num) hb))
        (mul_nonneg (by norm_num) hq))
        (mul_nonneg (by norm_num) hs))
        (mul_nonneg (by norm_num) (mul_nonneg hl hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg hl hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hl ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hlam hq)))
        (mul_nonneg (by norm_num) (mul_nonneg hb ht)))
        (mul_nonneg (by norm_num) (mul_nonneg hg hq)))
        (mul_nonneg (by norm_num) (mul_nonneg hp hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hq hs)))
        (mul_nonneg (by norm_num) (mul_nonneg hs hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hl) hlam)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hb)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hlam) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hl hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hb) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hlam hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hb) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hg) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hs) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hp) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hq hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hq hs) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hl) hlam) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hlam) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hl hq) hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hlam hp) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hg) hq) ht)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hp)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hp) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hp) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hg hq) hq) hs)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hb) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam hb) hq) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hp) hq) hq)))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg hg) hg) hq) hq)))

end Case176GlobalAttractor
