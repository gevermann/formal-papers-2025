module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import PaperLib.Probability.MixingCutoff.SeparationDistance
public import Papers.arxiv_2509_23069.PiecewiseAffine
public import Papers.arxiv_2509_23069.ProfileRealization

/-!
# Universal Subsequential Realization of Continuous Cutoff Profiles and Gumbel Realization

This module completes the formalization of Section 4.4 ("One chain to rule them all") and the
cutoff-profile bridges of Section 5 ("Comments and open questions"):

1. **Step-$0$ total-variation gap and fixed-index obstruction**: for any finite nonempty state space
   $S$, transition matrix $P$, and probability distribution $\pi$, the step-$0$ worst-case
   total-variation distance $d(0)$ satisfies $d(0) = 0$ or $1 / 2 \le d(0)$, leaving the open
   interval $(0, 1 / 2)$ unreachable at $m = 0$. Consequently, for any fixed $t_1 \in \mathbb{N}$,
   $w_1 > 0$, and enumeration $(a_m)_{m \in \mathbb{N}}$ of $\mathcal{L}$, the intermediate uniform
   bound $\sup_{c : t_n + c w_n \in \mathbb{N}} |d^{(m, n)}(t_n + c w_n) - a_m(c)| \le 2^{-(m + n)}$
   cannot hold simultaneously for all $m \ge 1$ at the fixed index $n = 1$.
2. **Universal subsequential realization (`exists_universal_markovChain_seq_subseq_tendsto`)**:
   interleaving the per-profile discrete realization sequences $Y^{(m, N)}$ along
   $N \mapsto Y^{((N.\mathrm{unpair}).1, N)}$ yields a single sequence of finite primitive Markov
   chains whose subsequences realize *every* continuous cutoff profile $p \in \mathcal{D}$ along any
   given scaling $(t_n, w_n)$ with $t_n \ge 1$, $w_n > 0$, and $w_n / t_n \to 0$.
3. **Gumbel cutoff profile realization and random-transposition bridges**: `gumbelCutoffProfile`
   ($c \mapsto 1 - e^{-e^{-c}}$) belongs to $\mathcal{D}$ and forms both discrete-time and
   continuous-time scaling triplets at the Diaconis–Shahshahani scale
   $t_n = \frac{1}{2} n \log n$, $w_n = \frac{1}{2} n$, realized unconditionally in total variation
   by finite primitive Markov chains and finite ergodic continuous-time Markov chain generators,
   together with conditional total-variation upper bounds from the random-transposition separation
   conjectures in `PaperLib.Probability.MixingCutoff.SeparationDistance`.

## Main declarations

* `tvDistVec_pow_zero_eq_one_sub`, `maxTvDist_zero_eq_zero_or_half_le`,
  `not_forall_exists_markovChain_scaledNatProfileSupDist_le_pow_at_fixed_index`:
  step-$0$ total-variation dichotomy $d(0) \in \{0\} \cup [1 / 2, 1]$ and compiling disproof of the
  fixed-$n$ display bound at $n = 1$ for every enumeration of $\mathcal{L}$.
* `scaledNatProfileSupDist_le_add_supProfileDist_of_mem_Icc`,
  `exists_universal_markovChain_seq_subseq_tendsto`,
  `exists_universal_markovChain_seq_simultaneous_logistic_and_gumbel`:
  single universal sequence of finite primitive Markov chains realizing all $p \in \mathcal{D}$
  along subsequences, with simultaneous realization of the logistic and Gumbel profiles.
* `isContCutoffProfile_gumbelCutoffProfile`, `isCutoffProfile_gumbelCutoffProfile`,
  `isContTimeScalingTriplet_randomTransposition_gumbel`,
  `exists_ergodicCTMC_gumbelCutoffProfile`, `exists_markovChain_seq_gumbelCutoffProfile`,
  `ctmcMaxTvDist_randomTransposition_le_of_minLikelihood`:
  membership of `gumbelCutoffProfile` in $\mathcal{D}$, continuous-time and discrete-time Gumbel
  realizations at the $\frac{1}{2} n \log n \pm \frac{1}{2} c n$ scale, and total-variation
  consequence of `RandomTranspositionMinLikelihoodConjecture`.

## Source correspondence

`main.tex` (`arXiv:2509.23069`):
* Section 4.4 (`main.tex:889-900`): `tvDistVec_pow_zero_eq_one_sub`,
  `maxTvDist_zero_eq_zero_or_half_le`,
  `not_forall_exists_markovChain_scaledNatProfileSupDist_le_pow_at_fixed_index`,
  `scaledNatProfileSupDist_le_add_supProfileDist_of_mem_Icc`,
  `exists_universal_markovChain_seq_subseq_tendsto`,
  `exists_universal_markovChain_seq_simultaneous_logistic_and_gumbel`.
* Section 5 (`main.tex:922-950`): `isContCutoffProfile_gumbelCutoffProfile`,
  `isCutoffProfile_gumbelCutoffProfile`,
  `isContTimeScalingTriplet_randomTransposition_gumbel`,
  `exists_ergodicCTMC_gumbelCutoffProfile`, `exists_markovChain_seq_gumbelCutoffProfile`,
  `ctmcMaxTvDist_randomTransposition_le_of_minLikelihood` (together with
  `Matrix.separationDistFrom`, `Matrix.maxSepDist`, `Matrix.ctmcSeparationDistFrom`,
  `Matrix.ctmcMaxSepDist`, `ProbabilityTheory.gumbelCutoffProfile`,
  `ProbabilityTheory.RandomTranspositionMinLikelihoodConjecture`,
  `ProbabilityTheory.RandomTranspositionSeparationConjecture`, and
  `ProbabilityTheory.RandomTranspositionContSeparationConjecture` in
  `PaperLib.Probability.MixingCutoff.SeparationDistance`).

## Formalization notes

* In Section 4.4 (`main.tex:890-893`), Eq. (4.6) asserts that for *every* pair
  $(m, n) \in (\mathbb{N}^*)^2$ there exists a Markov chain $X^{(m, n)}$ satisfying
  $\sup_{c : t_n + c w_n \in \mathbb{N}} |d^{(m, n)}(t_n + c w_n) - a_m(c)| \le 2^{-(m + n)}$.
  Evaluating at $c_n = -t_n / w_n$ gives $t_n + c_n w_n = 0$, whereas for every finite nonempty
  Markov chain $d(0) \in \{0\} \cup [1 / 2, 1]$ (`maxTvDist_zero_eq_zero_or_half_le`). Because
  $\mathcal{L}$ is uniformly dense in $\mathcal{D}$, infinitely many $a_m$ satisfy
  $a_m(-t_1 / w_1) \in (3 / 20, 7 / 20)$, forcing $|d(0) - a_m(-t_1 / w_1)| \ge 3 / 20 > 2^{-(m+1)}$
  for all $m \ge 2$ at $n = 1$
  (`not_forall_exists_markovChain_scaledNatProfileSupDist_le_pow_at_fixed_index`). By contrast, the
  discrete realization theorem yields for each fixed $m$ a sequence $Y^{(m, N)}$ whose scaled
  discrepancy at $(t_N, w_N)$ tends to $0$ as $N \to \infty$ (since $-t_N / w_N \to -\infty$ forces
  $a_m(-t_N / w_N) \to 1$), and interleaving via $X^{(N)} := Y^{((N.\mathrm{unpair}).1, N)}$ proves
  the universal subsequential realization theorem (`main.tex:895-900`) verbatim without changing its
  statement.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset Set ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Step-$0$ total-variation dichotomy and fixed-index obstruction -/

section StepZeroObstruction

private lemma maxTvDist_mem_Icc {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (t : ℕ) :
    P.maxTvDist π t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.maxTvDist_nonneg π t, Matrix.maxTvDist_le_of_forall zero_le_one
    fun _ hν ↦ tvDistVec_le_one ((hP.pow t).vecMul_isProbDist hν) hπ⟩

/-- At step $0$, the total-variation distance between row $x$ of $P^0 = 1$ and a probability
distribution $\pi$ equals $1 - \pi(x)$. -/
theorem tvDistVec_pow_zero_eq_one_sub {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π) (x : S) :
    tvDistVec ((P ^ 0) x) π = 1 - π x := by
  have hπx_le : π x ≤ 1 := by
    rw [← hπ.sum_eq_one]
    exact single_le_sum (fun y _ ↦ hπ.nonneg y) (mem_univ x)
  have herase : ∑ y ∈ univ.erase x, π y = 1 - π x := by
    have := add_sum_erase univ π (mem_univ x)
    linarith [hπ.sum_eq_one]
  rw [tvDistVec_apply, ← add_sum_erase univ _ (mem_univ x)]
  have hx : |(P ^ 0) x x - π x| = 1 - π x := by
    rw [pow_zero, Matrix.one_apply_eq, abs_of_nonneg (sub_nonneg.mpr hπx_le)]
  have hrest : ∑ y ∈ univ.erase x, |(P ^ 0) x y - π y| = 1 - π x := by
    calc ∑ y ∈ univ.erase x, |(P ^ 0) x y - π y|
        = ∑ y ∈ univ.erase x, π y := sum_congr rfl fun y hy ↦ by
            have hxy : x ≠ y := (mem_erase.mp hy).1.symm
            rw [pow_zero, Matrix.one_apply_ne hxy, zero_sub, abs_neg, abs_of_nonneg (hπ.nonneg y)]
      _ = 1 - π x := herase
  rw [hx, hrest]; ring

/-- For any finite nonempty state space $S$, matrix $P : \mathrm{Matrix}\,S\,S\,\mathbb{R}$, and
probability distribution $\pi$ on $S$, the step-$0$ worst-case total-variation distance satisfies
$d(0) = 0$ (when $|S| = 1$) or $1 / 2 \le d(0)$ (when $|S| \ge 2$). -/
theorem maxTvDist_zero_eq_zero_or_half_le {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π) :
    P.maxTvDist π 0 = 0 ∨ 1 / 2 ≤ P.maxTvDist π 0 := by
  by_cases hcard : Fintype.card S ≤ 1
  · left
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard
    rw [Matrix.maxTvDist_eq_sup']
    have hzero (x : S) : tvDistVec ((P ^ 0) x) π = 0 := by
      have huniv : (univ : Finset S) = {x} := by ext y; simp [Subsingleton.elim y x]
      have hπ1 : π x = 1 := by simpa [huniv] using hπ.sum_eq_one
      rw [tvDistVec_pow_zero_eq_one_sub P hπ x, hπ1, sub_self]
    refine le_antisymm (sup'_le _ _ fun x _ ↦ (hzero x).le) ?_
    obtain ⟨x₀⟩ := ‹Nonempty S›
    exact (hzero x₀).symm.le.trans (le_sup' (fun x ↦ tvDistVec ((P ^ 0) x) π) (mem_univ x₀))
  · right
    have hcard2 : 2 ≤ Fintype.card S := by omega
    have hex : ∃ x : S, π x ≤ 1 / 2 := by
      by_contra! hgt
      have hsum_gt : ∑ _ : S, (1 / 2 : ℝ) < ∑ x : S, π x :=
        sum_lt_sum_of_nonempty univ_nonempty fun x _ ↦ hgt x
      rw [sum_const, card_univ, nsmul_eq_mul, hπ.sum_eq_one] at hsum_gt
      have hge : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard2
      linarith
    obtain ⟨x, hx⟩ := hex
    rw [Matrix.maxTvDist_eq_sup']
    calc (1 / 2 : ℝ) ≤ 1 - π x := by linarith
      _ = tvDistVec ((P ^ 0) x) π := (tvDistVec_pow_zero_eq_one_sub P hπ x).symm
      _ ≤ univ.sup' univ_nonempty (fun y ↦ tvDistVec ((P ^ 0) y) π) :=
        le_sup' (fun y ↦ tvDistVec ((P ^ 0) y) π) (mem_univ x)

private lemma isContCutoffProfile_shift {p : ℝ → ℝ} (hp : IsContCutoffProfile p) (s : ℝ) :
    IsContCutoffProfile (fun x ↦ p (x - s)) := by
  refine ⟨hp.continuous.comp (continuous_id.sub continuous_const),
    fun x y hxy ↦ hp.antitone (sub_le_sub_right hxy s),
    fun x ↦ hp.mem_Icc (x - s), ?_, ?_⟩
  · exact hp.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · exact hp.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma exists_shifted_logistic_apply_eq (c₀ y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ p : ℝ → ℝ, IsContCutoffProfile p ∧ p c₀ = y := by
  obtain ⟨hy0, hy1⟩ := hy
  let u : ℝ := (1 - y) / y
  have hu_pos : 0 < u := div_pos (sub_pos.mpr hy1) hy0
  let s : ℝ := c₀ - Real.log u
  refine ⟨fun x ↦ logisticCutoffProfile (x - s),
    isContCutoffProfile_shift isContCutoffProfile_logisticCutoffProfile s, ?_⟩
  change logisticCutoffProfile (c₀ - s) = y
  have hsub : c₀ - s = Real.log u := by dsimp [s]; ring
  rw [hsub, logisticCutoffProfile_apply, Real.exp_log hu_pos]
  dsimp [u]
  field_simp [hy0.ne']
  ring

/-- **Fixed-index obstruction**: for *any* fixed $t_1 \in \mathbb{N}$, *any* $w_1 > 0$, and *any*
sequence $a : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ enumerating $\mathcal{L}$
(`Set.range a = ratPiecewiseAffineUnion`), it is false that every $m \ge 1$ admits a finite
nonempty Markov chain $(S, P, \pi)$ satisfying
$\sup_{c : t_1 + c w_1 \in \mathbb{N}} |d(t_1 + c w_1) - a_m(c)| \le 2^{-(m + 1)}$. -/
theorem not_forall_exists_markovChain_scaledNatProfileSupDist_le_pow_at_fixed_index
    (t₁ : ℕ) {w₁ : ℝ} (hw₁ : 0 < w₁) {a : ℕ → ℝ → ℝ}
    (ha_range : Set.range a = ratPiecewiseAffineUnion) :
    ¬ ∀ m : ℕ, 1 ≤ m →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
        (P : Matrix S S ℝ) (π : S → ℝ),
        IsStochasticMatrix P ∧ IsProbDist π ∧
          scaledNatProfileSupDist (P.maxTvDist π) t₁ w₁ (a m) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  intro hall
  set c₀ : ℝ := -(t₁ : ℝ) / w₁
  have hc₀ : (t₁ : ℝ) + c₀ * w₁ = ((0 : ℕ) : ℝ) := by
    dsimp [c₀]; rw [div_mul_cancel₀ _ hw₁.ne']; ring
  -- Pick y ∈ {1/5, 1/4, 3/10} avoiding both a 0 c₀ and a 1 c₀
  have hex_y : ∃ y : ℝ, y ∈ Set.Icc (1 / 5 : ℝ) (3 / 10) ∧ y ≠ a 0 c₀ ∧ y ≠ a 1 c₀ := by
    by_cases h1 : (1 / 5 : ℝ) ≠ a 0 c₀ ∧ (1 / 5 : ℝ) ≠ a 1 c₀
    · exact ⟨1 / 5, ⟨le_rfl, by norm_num⟩, h1.1, h1.2⟩
    · by_cases h2 : (1 / 4 : ℝ) ≠ a 0 c₀ ∧ (1 / 4 : ℝ) ≠ a 1 c₀
      · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, h2.1, h2.2⟩
      · refine ⟨3 / 10, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
        · intro heq0
          rcases not_and_or.mp h1 with h10 | h11 <;> rcases not_and_or.mp h2 with h20 | h21 <;>
            push Not at * <;> linarith
        · intro heq1
          rcases not_and_or.mp h1 with h10 | h11 <;> rcases not_and_or.mp h2 with h20 | h21 <;>
            push Not at * <;> linarith
  obtain ⟨y, ⟨hy_lo, hy_hi⟩, hy0, hy1⟩ := hex_y
  obtain ⟨p, hp, hpc₀⟩ := exists_shifted_logistic_apply_eq c₀ y
    ⟨by linarith, by linarith⟩
  let δ : ℝ := min (1 / 20) (min |y - a 0 c₀| |y - a 1 c₀|)
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr hy0)) (abs_pos.mpr (sub_ne_zero.mpr hy1)))
  obtain ⟨f, hf_mem, hf_lt⟩ := exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt hp hδ_pos
  obtain ⟨m, rfl⟩ := ha_range ▸ hf_mem
  have ha_prof : IsContCutoffProfile (a m) :=
    isContCutoffProfile_of_mem_ratPiecewiseAffineUnion hf_mem
  have hpt_lt : |a m c₀ - y| < δ := by
    rw [← hpc₀]
    exact (abs_sub_le_supProfileDist_of_mem_Icc ha_prof.mem_Icc hp.mem_Icc c₀).trans_lt hf_lt
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    have : δ ≤ |y - a 0 c₀| := (min_le_right _ _).trans (min_le_left _ _)
    rw [abs_sub_comm] at hpt_lt; linarith
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    have : δ ≤ |y - a 1 c₀| := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_sub_comm] at hpt_lt; linarith
  have hm2 : 2 ≤ m := by omega
  have hδ20 : δ ≤ 1 / 20 := min_le_left _ _
  have ham_bounds : 3 / 20 < a m c₀ ∧ a m c₀ < 7 / 20 := by
    have := abs_lt.mp hpt_lt
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, instF, instD, instN, P, π, hP, hπ, hsup⟩ := hall m (by omega)
  let _ := instF; let _ := instD; let _ := instN
  have hd0_bound : |P.maxTvDist π 0 - a m c₀| ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    (abs_sub_le_scaledNatProfileSupDist_of_mem_Icc
      (maxTvDist_mem_Icc hP hπ) ha_prof.mem_Icc hc₀).trans hsup
  have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (2 + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  rcases maxTvDist_zero_eq_zero_or_half_le P hπ with hd0 | hd0
  · rw [hd0, zero_sub, abs_neg, abs_of_nonneg (ha_prof.nonneg c₀)] at hd0_bound
    linarith [ham_bounds.1]
  · have := (abs_le.mp hd0_bound).2
    linarith [ham_bounds.2]

end StepZeroObstruction

/-! ### 2. Universal subsequential realization ("One chain to rule them all") -/

section UniversalRealization

/-- Triangle inequality bounding `scaledNatProfileSupDist d t w p` by the sum of
`scaledNatProfileSupDist d t w a` and the uniform profile distance `supProfileDist a p`. -/
theorem scaledNatProfileSupDist_le_add_supProfileDist_of_mem_Icc
    {d : ℕ → ℝ} {t : ℕ} {w : ℝ} {a p : ℝ → ℝ}
    (hd : ∀ m, d m ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ c, a c ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) :
    scaledNatProfileSupDist d t w p ≤
      scaledNatProfileSupDist d t w a + supProfileDist a p :=
  (scaledNatProfileSupDist_le_iff_of_mem_Icc hd hp).mpr fun c m hc ↦
    (abs_sub_le (d m) (a c) (p c)).trans (add_le_add
      (abs_sub_le_scaledNatProfileSupDist_of_mem_Icc hd ha hc)
      (abs_sub_le_supProfileDist_of_mem_Icc ha hp c))

private def interleaveSubseq (mr Nr : ℕ → ℕ) : ℕ → ℕ
  | 0 => Nat.pair (mr 0) (Nr 0)
  | r + 1 => Nat.pair (mr (r + 1)) (max (Nr (r + 1)) (interleaveSubseq mr Nr r + 1))

private lemma unpair_fst_interleaveSubseq (mr Nr : ℕ → ℕ) :
    ∀ r : ℕ, (interleaveSubseq mr Nr r).unpair.1 = mr r
  | 0 => by simp [interleaveSubseq]
  | r + 1 => by simp [interleaveSubseq]

private lemma le_interleaveSubseq (mr Nr : ℕ → ℕ) :
    ∀ r : ℕ, Nr r ≤ interleaveSubseq mr Nr r
  | 0 => Nat.right_le_pair (mr 0) (Nr 0)
  | _ + 1 => (le_max_left _ _).trans (Nat.right_le_pair _ _)

private lemma strictMono_interleaveSubseq (mr Nr : ℕ → ℕ) :
    StrictMono (interleaveSubseq mr Nr) :=
  strictMono_nat_of_lt_succ fun _ ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans (Nat.right_le_pair _ _))

/-- **Universal subsequential cutoff profile realization**: for any sequence of positive integers
$(t_n)_{n \in \mathbb{N}}$ (`1 ≤ t n`) and positive reals $(w_n)_{n \in \mathbb{N}}$ with
$w_n / t_n \to 0$, there exists a *single* sequence of finite primitive Markov chains
$(S_n, P_n, \pi_n)$ such that for *every* continuous cutoff profile $p \in \mathcal{D}$, some
strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ satisfies
$\sup_{c \in \mathbb{R} : t_{\varphi(n)} + c w_{\varphi(n)} \in \mathbb{N}}
|d^{(\varphi(n))}(t_{\varphi(n)} + c w_{\varphi(n)}) - p(c)| \to 0$. -/
theorem exists_universal_markovChain_seq_subseq_tendsto {t : ℕ → ℕ} {w : ℕ → ℝ}
    (ht : ∀ n, 1 ≤ t n) (hw : ∀ n, 0 < w n)
    (hwt : Tendsto (fun n ↦ w n / (t n : ℝ)) atTop (𝓝 0)) :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        ∀ {p : ℝ → ℝ}, IsContCutoffProfile p →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun n ↦ scaledNatProfileSupDist
              ((P (φ n)).maxTvDist (π (φ n))) (t (φ n)) (w (φ n)) p) atTop (𝓝 0) := by
  classical
  choose Sm instFin instDec instNe Pm πm hStoch hPrim hProb hStat hTend using
    fun m : ℕ ↦ exists_markovChain_seq_scaledNatProfileSupDist_tendsto ht hw hwt
      (isContCutoffProfile_denseContCutoffProfileSeq m).isCutoffProfile
  let dGrid : ℕ → ℕ → ℕ → ℝ := fun m N k ↦
    @Matrix.maxTvDist (Sm m N) (instFin m N) (instDec m N) (Pm m N) (πm m N) k
  have hdGrid_mem (m N k : ℕ) : dGrid m N k ∈ Set.Icc (0 : ℝ) 1 := by
    let _ := instFin m N; let _ := instDec m N
    exact maxTvDist_mem_Icc (hStoch m N) (hProb m N) k
  let S : ℕ → Type := fun N ↦ Sm N.unpair.1 N
  let instF : ∀ N, Fintype (S N) := fun N ↦ instFin N.unpair.1 N
  let instD : ∀ N, DecidableEq (S N) := fun N ↦ instDec N.unpair.1 N
  let instN : ∀ N, Nonempty (S N) := fun N ↦ instNe N.unpair.1 N
  let P : ∀ N, Matrix (S N) (S N) ℝ := fun N ↦ Pm N.unpair.1 N
  let π : ∀ N, S N → ℝ := fun N ↦ πm N.unpair.1 N
  refine ⟨S, instF, instD, instN, P, π,
    fun N ↦ hStoch N.unpair.1 N,
    fun N ↦ hPrim N.unpair.1 N,
    fun N ↦ hProb N.unpair.1 N,
    fun N ↦ hStat N.unpair.1 N, ?_⟩
  intro p hp
  let η : ℕ → ℝ := fun r ↦ 1 / (2 * ((r : ℝ) + 1))
  have hη_pos (r : ℕ) : 0 < η r := by positivity
  choose mr hmr using fun r : ℕ ↦
    exists_supProfileDist_denseContCutoffProfileSeq_lt hp (hη_pos r)
  choose Nr hNr using fun r : ℕ ↦
    eventually_atTop.mp ((hTend (mr r)).eventually (gt_mem_nhds (hη_pos r)))
  let φ : ℕ → ℕ := interleaveSubseq mr Nr
  refine ⟨φ, strictMono_interleaveSubseq mr Nr, ?_⟩
  have hmaj_lim : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun r ↦ scaledNatProfileSupDist_nonneg _ _ _ _)
    (Eventually.of_forall fun r ↦ ?_)
  have hd_eq : @Matrix.maxTvDist (S (φ r)) (instF (φ r)) (instD (φ r)) (P (φ r)) (π (φ r)) =
      dGrid (mr r) (φ r) := by
    change dGrid (φ r).unpair.1 (φ r) = dGrid (mr r) (φ r)
    rw [unpair_fst_interleaveSubseq mr Nr r]
  rw [hd_eq]
  have htri := scaledNatProfileSupDist_le_add_supProfileDist_of_mem_Icc
    (hdGrid_mem (mr r) (φ r))
    (isContCutoffProfile_denseContCutoffProfileSeq (mr r)).mem_Icc
    hp.mem_Icc (t := t (φ r)) (w := w (φ r))
  have h1 : scaledNatProfileSupDist (dGrid (mr r) (φ r)) (t (φ r)) (w (φ r))
      (denseContCutoffProfileSeq (mr r)) < η r :=
    hNr r (φ r) (le_interleaveSubseq mr Nr r)
  have h2 : supProfileDist (denseContCutoffProfileSeq (mr r)) p < η r := hmr r
  have hsum : η r + η r = 1 / ((r : ℝ) + 1) := by
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    dsimp [η]; field_simp [hr1]; ring
  linarith

/-! ### 3. Gumbel cutoff profile realization and Section 5 random-transposition bridges -/

/-- The Gumbel profile $c \mapsto 1 - e^{-e^{-c}}$ belongs to the space $\mathcal{D}$ of continuous
cutoff profiles. -/
theorem isContCutoffProfile_gumbelCutoffProfile :
    IsContCutoffProfile gumbelCutoffProfile :=
  ⟨continuous_gumbelCutoffProfile, antitone_gumbelCutoffProfile, gumbelCutoffProfile_mem_Icc,
    tendsto_gumbelCutoffProfile_atBot, tendsto_gumbelCutoffProfile_atTop⟩

/-- The Gumbel profile $c \mapsto 1 - e^{-e^{-c}}$ is a cutoff profile (`IsCutoffProfile`). -/
theorem isCutoffProfile_gumbelCutoffProfile :
    IsCutoffProfile gumbelCutoffProfile :=
  isContCutoffProfile_gumbelCutoffProfile.isCutoffProfile

/-- Intended-domain witness for `exists_universal_markovChain_seq_subseq_tendsto`: at the diverging
scale $t_n = (n + 1)^2$, $w_n = n + 1$, a *single* sequence of finite primitive Markov chains
simultaneously admits a subsequence converging to `logisticCutoffProfile` and a subsequence
converging to `gumbelCutoffProfile`. -/
theorem exists_universal_markovChain_seq_simultaneous_logistic_and_gumbel :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ)
      (φ₁ φ₂ : ℕ → ℕ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        StrictMono φ₁ ∧ StrictMono φ₂ ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P (φ₁ n)).maxTvDist (π (φ₁ n)))
          ((φ₁ n + 1) ^ 2) ((φ₁ n : ℝ) + 1) logisticCutoffProfile) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P (φ₂ n)).maxTvDist (π (φ₂ n)))
          ((φ₂ n + 1) ^ 2) ((φ₂ n : ℝ) + 1) gumbelCutoffProfile) atTop (𝓝 0) := by
  have hwt : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (((n + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hinv.congr fun n ↦ ?_
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hpos]
  obtain ⟨S, iF, iD, iN, P, π, hSt, hPr, hPb, hSm, huniv⟩ :=
    exists_universal_markovChain_seq_subseq_tendsto
      (t := fun n ↦ (n + 1) ^ 2) (w := fun n ↦ (n : ℝ) + 1)
      (fun n ↦ Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos n)))
      (fun n ↦ by positivity) hwt
  obtain ⟨φ₁, hφ₁_mono, hφ₁_lim⟩ := huniv isContCutoffProfile_logisticCutoffProfile
  obtain ⟨φ₂, hφ₂_mono, hφ₂_lim⟩ := huniv isContCutoffProfile_gumbelCutoffProfile
  exact ⟨S, iF, iD, iN, P, π, φ₁, φ₂, hSt, hPr, hPb, hSm, hφ₁_mono, hφ₂_mono, hφ₁_lim, hφ₂_lim⟩

/-- Continuous-time scaling triplet at the Diaconis–Shahshahani random transposition scale
$t_n = \frac{1}{2} n \log n$, $w_n = \frac{1}{2} n$ (for $n \ge 2$) with Gumbel profile
$p(c) = 1 - e^{-e^{-c}}$. -/
theorem isContTimeScalingTriplet_randomTransposition_gumbel :
    IsContTimeScalingTriplet
      (fun n : ℕ ↦ if 2 ≤ n then (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) else 1)
      (fun n : ℕ ↦ if 2 ≤ n then (1 / 2 : ℝ) * (n : ℝ) else 1 / 2)
      gumbelCutoffProfile := by
  set t : ℕ → ℝ := fun n ↦ if 2 ≤ n then (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) else 1
  set w : ℕ → ℝ := fun n ↦ if 2 ≤ n then (1 / 2 : ℝ) * (n : ℝ) else 1 / 2
  have ht_pos (n : ℕ) : 0 < t n := by
    dsimp [t]; split_ifs with hn
    · have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact mul_pos (by positivity) (Real.log_pos h1)
    · norm_num
  have hw_pos (n : ℕ) : 0 < w n := by
    dsimp [w]; split_ifs with hn <;> positivity
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwt : Tendsto (fun n ↦ w n / t n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hlog_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [t, w, Function.comp_apply]
    rw [ite_eq_left hn, ite_eq_left hn]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    field_simp [hn_ne, hlog_ne]
  have hsw : Tendsto (fun n ↦ Real.sqrt (t n) / w n) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun n ↦ div_nonneg (Real.sqrt_nonneg _) (hw_pos n).le) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [t, w]; rw [ite_eq_left hn, ite_eq_left hn]
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hr := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at hr
      linarith
    have hsq_le : Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ))]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
          (1 / 2 : ℝ) * (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h2 : (1 / 2 : ℝ) * (n : ℝ) * (2 * Real.sqrt (n : ℝ)) =
          ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [Real.sqrt_eq_rpow, sq, ← Real.rpow_add hn0, show (3 / 4 : ℝ) + 3 / 4 = 1 + 1 / 2 by
          norm_num, Real.rpow_add hn0, Real.rpow_one]
        ring
      linarith
    calc Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ))
        ≤ (n : ℝ) ^ (3 / 4 : ℝ) / ((1 / 2 : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h14_ne : ((n : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
          rw [div_eq_div_iff (by positivity) h14_ne, ← Real.rpow_add hn0,
            show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
          ring
  exact ⟨ht_pos, hw_pos, hsw, hwt, isContCutoffProfile_gumbelCutoffProfile⟩

/-- Unconditional total-variation realization of the Gumbel cutoff profile at the
Diaconis–Shahshahani random transposition scale $\frac{1}{2} n (\log n + c)$ by finite ergodic
continuous-time Markov chain generators. -/
theorem exists_ergodicCTMC_gumbelCutoffProfile :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (Q : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsErgodicGenerator (Q n)) ∧ (∀ n, IsProbDist (π n)) ∧ (∀ n, π n ᵥ* Q n = 0) ∧
        HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n))
          (fun n : ℕ ↦ if 2 ≤ n then (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) else 1)
          (fun n : ℕ ↦ if 2 ≤ n then (1 / 2 : ℝ) * (n : ℝ) else 1 / 2)
          gumbelCutoffProfile :=
  exists_ergodicCTMC_hasCTMCCutoffProfile isContTimeScalingTriplet_randomTransposition_gumbel

/-- Unconditional discrete-time total-variation realization of `gumbelCutoffProfile` at
$t_n = \max 1 \lfloor \frac{1}{2} n \log n \rfloor$, $w_n = \frac{1}{2} (n + 1)$. -/
theorem exists_markovChain_seq_gumbelCutoffProfile :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P n).maxTvDist (π n))
          (max 1 ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊)
          ((1 / 2 : ℝ) * ((n : ℝ) + 1)) gumbelCutoffProfile) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwt : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) * ((n : ℝ) + 1)) /
      ((max 1 ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦ 4 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 3,
      hlog_top.eventually (eventually_ge_atTop (4 : ℝ))] with n hn3 hln4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hprod_ge : 4 ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith
    have hfl_ge : (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
        ((max 1 ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - 1 <
          (⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))]
      have h2 : (⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊ : ℝ) ≤
          ((max 1 ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hnum_le : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    calc ((1 / 2 : ℝ) * ((n : ℝ) + 1)) /
            ((max 1 ⌊(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ)
        ≤ (n : ℝ) / ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div₀ hn_pos.le hnum_le (by positivity) hfl_ge
      _ = 4 / Real.log (n : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hln_ne : Real.log (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Real.log (n : ℝ)).ne'
          field_simp [hn_ne, hln_ne]
  exact exists_markovChain_seq_scaledNatProfileSupDist_tendsto
    (fun _ ↦ le_max_left 1 _) (fun _ ↦ by positivity) hwt isCutoffProfile_gumbelCutoffProfile

/-- Conditional total-variation consequence of `RandomTranspositionMinLikelihoodConjecture`: for
every $n \ge 2$, $t \ge 0$, and $n$-cycle $\gamma \in \mathfrak{S}_n$, the worst-case
continuous-time total-variation distance of random transpositions on $\mathfrak{S}_n$ is bounded
above by the $n$-cycle likelihood defect $1 - n!\,p_t(1, \gamma)$. -/
theorem ctmcMaxTvDist_randomTransposition_le_of_minLikelihood
    (h : RandomTranspositionMinLikelihoodConjecture) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {γ : Equiv.Perm (Fin n)} (hγ_cyc : γ.IsCycle) (hγ_card : γ.support.card = n) :
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    (groupActionGenerator (X := Equiv.Perm (Fin n))
      (TauCeti.randomTranspositionDist n)).ctmcMaxTvDist
        (uniformDist (Equiv.Perm (Fin n))) t ≤
      1 - (n.factorial : ℝ) *
        groupActionSemigroup (TauCeti.randomTranspositionDist n) t (1 : Equiv.Perm (Fin n)) γ := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  exact (Matrix.ctmcMaxTvDist_le_ctmcMaxSepDist
    (isMarkovGenerator_groupActionGenerator TauCeti.randomTranspositionDist_nonneg)
    (isProbDist_uniformDist _) (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    ht).trans_eq (ctmcMaxSepDist_randomTransposition_of_minLikelihood h hn ht hγ_cyc hγ_card)

end UniversalRealization

end Papers.arxiv_2509_23069
