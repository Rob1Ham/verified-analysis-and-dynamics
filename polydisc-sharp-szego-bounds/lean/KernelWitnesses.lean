import SmoothedKernels
noncomputable section
open Real Complex Set MeasureTheory Filter Topology
open scoped Interval
namespace PositiveBidisc

def K11 (ε:ℝ)(y:ℂ)(α:ℝ):ℂ:=∫s in (0:ℝ)..1,
    y*(s:ℂ)^3/((1-firstArgument ε 0 α*(s:ℂ))^2*(1-y*(s:ℂ))^2)

theorem K12_regular_example : 0<‖K12 (1/2) (1/4)‖ ∧
    (∫s in (0:ℝ)..1,|(0:ℝ)|/(1-s+|(0:ℝ)|)^2)=0:=by
  let P(s:ℝ):=(1/2:ℝ)*(1/4)*s^3/((1-(1/2)*s)^2*(1-(1/4)*s)^2)
  have pp:0<∫s in (0:ℝ)..1,P s:=by
    apply intervalIntegral.integral_pos zero_lt_one
    · unfold P;fun_prop (disch:=intro s hs;apply mul_ne_zero <;> apply pow_ne_zero <;> linarith [hs.2])
    · intro s hs;unfold P;positivity [hs.1]
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by norm_num [P]⟩
  have eq:K12 (1/2) (1/4)= -((∫s in (0:ℝ)..1,P s:ℝ):ℂ):=by
    rw [←intervalIntegral.integral_ofReal,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr;intro s _;dsimp [P];push_cast;ring
  rw [eq,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp]
  exact ⟨pp,by simp⟩

theorem K12_source_estimate {ε t τ α β:ℝ}(ep:0<ε)(eu:ε≤1)(tp:0<t)(tu:t≤1)(rn:0≤τ)(ru:τ≤1)(angle:|β|≤Real.pi):
    ‖K12 (firstArgument ε 0 α) (firstArgument t τ β)‖≤
      81*(2*(1+Real.pi))^2/(t+τ+|β|)^2:=by
  let x:=firstArgument ε 0 α
  let y:=firstArgument t τ β
  have normArg {a b s:ℝ}(au:a≤1)(bu:b≤1):‖firstArgument a b s‖=(1-a)*(1-b):=by
    unfold firstArgument
    rw [norm_mul,norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bu))]
  have hx:‖x‖<1:=by dsimp [x];rw [normArg eu (by norm_num)];linarith
  have hy:‖y‖<1:=by dsimp [y];rw [normArg tu ru];linarith [mul_le_of_le_one_right (sub_nonneg.mpr tu) (show 1-τ≤1 by linarith)]
  have fac:=K12_uniform hx hy
  let d:=1-(1-t)*(1-τ)
  have td:t≤d:=by unfold d;nlinarith [mul_nonneg rn (sub_nonneg.mpr tu)]
  have rd:τ≤d:=by unfold d;nlinarith [mul_nonneg tp.le (sub_nonneg.mpr ru)]
  have du:d≤1:=by unfold d;nlinarith [mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr ru)]
  have fromChord:=(BidiscDistance.lemma_3_3 (tp.le.trans td) du angle).2.1
  change (d+|β|)/(1+Real.pi)≤‖1-((1-d:ℝ):ℂ)*Complex.exp ((β:ℂ)*I)‖ at fromChord
  rw [show 1-d=(1-t)*(1-τ) by dsimp [d];ring] at fromChord
  have chord: d+|β|≤(1+Real.pi)*‖1-y‖:=by
    rw [mul_comm (1+Real.pi)];unfold y firstArgument;exact (div_le_iff₀ (by positivity)).mp fromChord
  have le:t+τ+|β|≤2*(1+Real.pi)*‖1-y‖:=by nlinarith only [chord,td,rd,abs_nonneg β]
  have s:0<t+τ+|β|:=by positivity
  have yn:0<‖1-y‖:=norm_pos_iff.2 (by intro h;have p:=sub_eq_zero.mp h;simp [←p] at hy)
  apply fac.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ s.le le 2]

end PositiveBidisc
