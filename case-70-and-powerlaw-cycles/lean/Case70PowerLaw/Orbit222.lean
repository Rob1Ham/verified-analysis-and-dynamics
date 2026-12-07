import Case70PowerLaw.Enclosure

/-!
# The Orbit from `(2, 2, 2)`: Exact Iterates and Enclosures of Its Six Limits

Kernel-checked exact rational iterates `x 3, …, x 19` and six-decimal limit enclosures for
Conjecture 5.70.1 of Camouzis and Ladas (2008, p. 229).
-/

open Filter Topology
noncomputable section
namespace Orbit222

variable {x : ℕ → ℝ}

/-- All terms are positive. -/
theorem pos (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) : ∀ n, 0 < x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [h0]; norm_num
    | 1 => rw [h1]; norm_num
    | 2 => rw [h2]; norm_num
    | n+3 =>
      rw [rec]
      exact div_pos (add_pos one_pos (ih _ (by omega)))
        (add_pos (ih _ (by omega)) (ih _ (by omega)))

/-- The equation is the normalized critical equation with `q = 1`. -/
theorem normal (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) :
    ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + 1 * x n) := by
  intro n; rw [one_mul]; exact rec n

/-- The exact values of `x 3, …, x 19`. -/
theorem values (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) :
    x 3 = 3 / 4 ∧
    x 4 = 7 / 16 ∧
    x 5 = 23 / 44 ∧
    x 6 = 268 / 209 ∧
    x 7 = 7632 / 3211 ∧
    x 8 = 477092 / 255021 ∧
    x 9 = 153011617 / 195029196 ∧
    x 10 = 1117559050543 / 2660027114384 ∧
    x 11 = 321121267121949489 / 600430751228430452 ∧
    x 12 = 179729549211051846187757436 / 141070826377217231833725893 ∧
    x 13 = 853337697369366792090822455599232104336 / 358346680803725253090555861409473855983 ∧
    x 14 = 14265344341925946566035279690490981651564928627838494788 / 7631327530999333077521703753348525605218574152275895669 ∧
    x 15 = 3088981596024338185873849400516607478644693494273620857792865876461217392913003101 / 3935202130844730483798819222315611413703908979439559592570656559329462608900693148 ∧
    x 16 = 2517092923879071396101623610224173796601836132150305325764201818325889717952957501004243105801939090216965025659933307767 / 5994099969966140551373101368385041806234298766041072568510653264763159818576645621064316227402092162510496121122436442896 ∧
    x 17 = 3820688273673344122437410235518740809574628345427013392452293389504473571931896541715603173475218635952164686409551566659056708569995380273459010715386834745861515443560681091 / 7142020020227813804722575944786710519784880663234814520905846837851917453231756996014058019638346400451437563304855804535909769583341757223082270281230551069922096291084833308 ∧
    x 18 = 43140473037989036565278815671384736249204405748486090043137763667261701177108988651580477388900876315076639852239133242528684846420979974413589783111160126197428649888008586084949684286866035497740123142188712811982575557745562407422697510483701620114638052 / 33863779405648278372690113938973741749182342749164577707772618209180487031395294365956735694172117140418072572667510175097368749017425720392314203077171679148434023628339433960036863539104345781755443455930993834269174199717688191975330583803319329588570051 ∧
    x 19 = 461571187259671534630892041756931049071472215519947674059457579857363196006350396791473178817777034552519029628550768339652065330991224101210638248166878442436264530503852753917266352067717585676838857591500893809618293469255229105775047374098302481507924618035414564886337214314960623853008320856336385091328555426900981421266176433491589200524479681589068179560990050963986288 / 193825808509191965334801905071167310583711279122223518064364770646086991640257673378838460621314487742487407891173665651143705434635028771568709150377655259582341764245672375882171431643386428663729755745520470287047140707046586320392972670208321116972427828892126419304257044036994684286553970748679341228083719920079695377219331552320513540276660261960864454854557830355650209 := by
  have h3 : x 3 = 3 / 4 := by
    rw [show x 3 = (1 + x 2) / (x 1 + x 0) from rec 0, h2, h1, h0]; norm_num
  have h4 : x 4 = 7 / 16 := by
    rw [show x 4 = (1 + x 3) / (x 2 + x 1) from rec 1, h3, h2, h1]; norm_num
  have h5 : x 5 = 23 / 44 := by
    rw [show x 5 = (1 + x 4) / (x 3 + x 2) from rec 2, h4, h3, h2]; norm_num
  have h6 : x 6 = 268 / 209 := by
    rw [show x 6 = (1 + x 5) / (x 4 + x 3) from rec 3, h5, h4, h3]; norm_num
  have h7 : x 7 = 7632 / 3211 := by
    rw [show x 7 = (1 + x 6) / (x 5 + x 4) from rec 4, h6, h5, h4]; norm_num
  have h8 : x 8 = 477092 / 255021 := by
    rw [show x 8 = (1 + x 7) / (x 6 + x 5) from rec 5, h7, h6, h5]; norm_num
  have h9 : x 9 = 153011617 / 195029196 := by
    rw [show x 9 = (1 + x 8) / (x 7 + x 6) from rec 6, h8, h7, h6]; norm_num
  have h10 : x 10 = 1117559050543 / 2660027114384 := by
    rw [show x 10 = (1 + x 9) / (x 8 + x 7) from rec 7, h9, h8, h7]; norm_num
  have h11 : x 11 = 321121267121949489 / 600430751228430452 := by
    rw [show x 11 = (1 + x 10) / (x 9 + x 8) from rec 8, h10, h9, h8]; norm_num
  have h12 : x 12 = 179729549211051846187757436 / 141070826377217231833725893 := by
    rw [show x 12 = (1 + x 11) / (x 10 + x 9) from rec 9, h11, h10, h9]; norm_num
  have h13 : x 13 = 853337697369366792090822455599232104336 / 358346680803725253090555861409473855983 := by
    rw [show x 13 = (1 + x 12) / (x 11 + x 10) from rec 10, h12, h11, h10]; norm_num
  have h14 : x 14 = 14265344341925946566035279690490981651564928627838494788 / 7631327530999333077521703753348525605218574152275895669 := by
    rw [show x 14 = (1 + x 13) / (x 12 + x 11) from rec 11, h13, h12, h11]; norm_num
  have h15 : x 15 = 3088981596024338185873849400516607478644693494273620857792865876461217392913003101 / 3935202130844730483798819222315611413703908979439559592570656559329462608900693148 := by
    rw [show x 15 = (1 + x 14) / (x 13 + x 12) from rec 12, h14, h13, h12]; norm_num
  have h16 : x 16 = 2517092923879071396101623610224173796601836132150305325764201818325889717952957501004243105801939090216965025659933307767 / 5994099969966140551373101368385041806234298766041072568510653264763159818576645621064316227402092162510496121122436442896 := by
    rw [show x 16 = (1 + x 15) / (x 14 + x 13) from rec 13, h15, h14, h13]; norm_num
  have h17 : x 17 = 3820688273673344122437410235518740809574628345427013392452293389504473571931896541715603173475218635952164686409551566659056708569995380273459010715386834745861515443560681091 / 7142020020227813804722575944786710519784880663234814520905846837851917453231756996014058019638346400451437563304855804535909769583341757223082270281230551069922096291084833308 := by
    rw [show x 17 = (1 + x 16) / (x 15 + x 14) from rec 14, h16, h15, h14]; norm_num
  have h18 : x 18 = 43140473037989036565278815671384736249204405748486090043137763667261701177108988651580477388900876315076639852239133242528684846420979974413589783111160126197428649888008586084949684286866035497740123142188712811982575557745562407422697510483701620114638052 / 33863779405648278372690113938973741749182342749164577707772618209180487031395294365956735694172117140418072572667510175097368749017425720392314203077171679148434023628339433960036863539104345781755443455930993834269174199717688191975330583803319329588570051 := by
    rw [show x 18 = (1 + x 17) / (x 16 + x 15) from rec 15, h17, h16, h15]; norm_num
  have h19 : x 19 = 461571187259671534630892041756931049071472215519947674059457579857363196006350396791473178817777034552519029628550768339652065330991224101210638248166878442436264530503852753917266352067717585676838857591500893809618293469255229105775047374098302481507924618035414564886337214314960623853008320856336385091328555426900981421266176433491589200524479681589068179560990050963986288 / 193825808509191965334801905071167310583711279122223518064364770646086991640257673378838460621314487742487407891173665651143705434635028771568709150377655259582341764245672375882171431643386428663729755745520470287047140707046586320392972670208321116972427828892126419304257044036994684286553970748679341228083719920079695377219331552320513540276660261960864454854557830355650209 := by
    rw [show x 19 = (1 + x 18) / (x 17 + x 16) from rec 16, h18, h17, h16]; norm_num
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- The limit of the class of `i` is also the limit of the class of `6j+i`. -/
theorem shift_class {l : ℝ} {i : ℕ}
    (hl : Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 l)) (j : ℕ) :
    Tendsto (fun k : ℕ => x (6*k+(6*j+i))) atTop (𝓝 l) := by
  have := (tendsto_add_atTop_iff_nat j).2 hl
  refine this.congr (fun k => ?_)
  congr 1; ring

/-- **The step that gives primality.**  The limit of `x (6k+1)` lies in `[2, 8/3]`. -/
theorem class_one_bounds (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) {l : ℝ}
    (hl : Tendsto (fun k : ℕ => x (6*k+1)) atTop (𝓝 l)) : 2 ≤ l ∧ l ≤ 8/3 := by
  obtain ⟨h3, -⟩ := values h0 h1 h2 rec
  have lb := (CriticalSix.limit_between one_pos (pos h0 h1 h2 rec) (normal rec) 1 hl).2
  simp only [Nat.reduceAdd] at lb
  rw [h1, h2, h3] at lb
  have := lb (by norm_num)
  refine ⟨this.1, ?_⟩
  have h := this.2
  norm_num at h ⊢
  linarith

/-- Reciprocal bounds. -/
theorem recip_bounds {a b u v : ℝ} (hu : 0 < u) (hab : b = a⁻¹)
    (h1 : u ≤ b) (h2 : b ≤ v) : 1 / v ≤ a ∧ a ≤ 1 / u := by
  have hb : 0 < b := lt_of_lt_of_le hu h1
  have : a = 1 / b := by rw [hab]; simp
  rw [this]
  exact ⟨one_div_le_one_div_of_le hb h2, one_div_le_one_div_of_le hu h1⟩

/-- **Enclosures of the three limits `ℓ 3, ℓ 4, ℓ 5` from `x 15, …, x 19`.** -/
theorem enclosures_345 (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) {ℓ : ℕ → ℝ}
    (lim : ∀ i, Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 (ℓ i))) :
    (0.784961354 ≤ ℓ 3 ∧ ℓ 3 ≤ 0.784973011) ∧
    (0.419924356 ≤ ℓ 4 ∧ ℓ 4 ≤ 0.419928420) ∧
    (0.534959054 ≤ ℓ 5 ∧ ℓ 5 ≤ 0.534961330) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h15, h16, h17, h18, h19⟩ :=
    values h0 h1 h2 rec
  have hx := pos h0 h1 h2 rec
  have hn := normal rec
  have l3 := (CriticalSix.limit_between one_pos hx hn 15 (shift_class (lim 3) 2)).2
  have l4 := (CriticalSix.limit_between one_pos hx hn 16 (shift_class (lim 4) 2)).1
  have l5 := (CriticalSix.limit_between one_pos hx hn 17 (shift_class (lim 5) 2)).2
  simp only [Nat.reduceAdd] at l3 l4 l5
  rw [h15, h16, h17] at l3
  rw [h16, h17, h18] at l4
  rw [h17, h18, h19] at l5
  have b3 := l3 (by norm_num)
  have b4 := l4 (by norm_num)
  have b5 := l5 (by norm_num)
  refine ⟨⟨le_trans (by norm_num) b3.1, le_trans b3.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) b4.1, le_trans b4.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) b5.1, le_trans b5.2 (by norm_num)⟩⟩

/-- **Six-decimal enclosures of the six limits.** -/
theorem enclosures (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) {ℓ : ℕ → ℝ}
    (lim : ∀ i, Tendsto (fun k : ℕ => x (6*k+i)) atTop (𝓝 (ℓ i))) :
    (1.273929 ≤ ℓ 0 ∧ ℓ 0 ≤ 1.273949) ∧
    (2.381358 ≤ ℓ 1 ∧ ℓ 1 ≤ 2.381382) ∧
    (1.869293 ≤ ℓ 2 ∧ ℓ 2 ≤ 1.869302) ∧
    (0.784961 ≤ ℓ 3 ∧ ℓ 3 ≤ 0.784974) ∧
    (0.419924 ≤ ℓ 4 ∧ ℓ 4 ≤ 0.419929) ∧
    (0.534959 ≤ ℓ 5 ∧ ℓ 5 ≤ 0.534962) := by
  obtain ⟨b3, b4, b5⟩ := enclosures_345 h0 h1 h2 rec lim
  obtain ⟨-, -, -, sh⟩ :=
    CriticalSix.limits_shape one_pos (pos h0 h1 h2 rec) (normal rec) lim
  have r0 := recip_bounds (by norm_num) (sh 0).2 b3.1 b3.2
  have r1 := recip_bounds (by norm_num) (sh 1).2 b4.1 b4.2
  have r2 := recip_bounds (by norm_num) (sh 2).2 b5.1 b5.2
  refine ⟨⟨le_trans (by norm_num) r0.1, le_trans r0.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) r1.1, le_trans r1.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) r2.1, le_trans r2.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) b3.1, le_trans b3.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) b4.1, le_trans b4.2 (by norm_num)⟩,
    ⟨le_trans (by norm_num) b5.1, le_trans b5.2 (by norm_num)⟩⟩

/-- **Each of the six classes is monotone.** -/
theorem classes_monotone (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n+3) = (1 + x (n+2)) / (x (n+1) + x n)) :
    Antitone (fun k : ℕ => x (6*k)) ∧ Monotone (fun k : ℕ => x (6*k+1)) ∧
    Antitone (fun k : ℕ => x (6*k+2)) ∧ Monotone (fun k : ℕ => x (6*k+3)) ∧
    Antitone (fun k : ℕ => x (6*k+4)) ∧ Monotone (fun k : ℕ => x (6*k+5)) := by
  obtain ⟨h3, h4, h5, h6, h7, -⟩ := values h0 h1 h2 rec
  have hx := pos h0 h1 h2 rec
  have hn := normal rec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CriticalSix.class_antitone one_pos hx hn (n := 0)
      (by simp only [Nat.reduceAdd]; rw [h0, h1, h2]; norm_num)
  · exact CriticalSix.class_monotone one_pos hx hn (n := 1)
      (by simp only [Nat.reduceAdd]; rw [h1, h2, h3]; norm_num)
  · exact CriticalSix.class_antitone one_pos hx hn (n := 2)
      (by simp only [Nat.reduceAdd]; rw [h2, h3, h4]; norm_num)
  · exact CriticalSix.class_monotone one_pos hx hn (n := 3)
      (by simp only [Nat.reduceAdd]; rw [h3, h4, h5]; norm_num)
  · exact CriticalSix.class_antitone one_pos hx hn (n := 4)
      (by simp only [Nat.reduceAdd]; rw [h4, h5, h6]; norm_num)
  · exact CriticalSix.class_monotone one_pos hx hn (n := 5)
      (by simp only [Nat.reduceAdd]; rw [h5, h6, h7]; norm_num)

end Orbit222
