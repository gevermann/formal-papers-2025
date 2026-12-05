module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12718.Defs

/-!
# Failure of pNML and pNML-2 on the 1-Unique-Value Class

Formalization of Section IX (`\label{pNMLs}`, Theorem 10) and Appendix C of "Leave-One-Out
Learning with Log-Loss" (`arXiv:2511.12718v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.zerosLastTrue`: binary sequence equal to `false` ($0$) on the
  training coordinates and `true` ($1$) at the final test coordinate.
- `Papers.arxiv_2511_12718.maxJointLikelihood_oneUniqueValueClass_zeros_of_exists_ne`,
  `Papers.arxiv_2511_12718.mleTestProb_oneUniqueValueClass_zeros_of_exists_ne`,
  `Papers.arxiv_2511_12718.maxJointLikelihood_oneUniqueValueClass_zeros`,
  `Papers.arxiv_2511_12718.mleTestProb_oneUniqueValueClass_zeros`,
  `Papers.arxiv_2511_12718.maxJointLikelihood_oneUniqueValueClass_zerosLastTrue`,
  `Papers.arxiv_2511_12718.mleTestProb_oneUniqueValueClass_zerosLastTrue`: joint and test-point
  maximum likelihood values equal to $1$ on `oneUniqueValueClass`.
- `Papers.arxiv_2511_12718.pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_of_exists_ne`,
  `Papers.arxiv_2511_12718.pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros`,
  `Papers.arxiv_2511_12718.pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_true`: both `pNML`
  and `pNML-2` assign probability $1 / 2$ to both `false` ($0$) and `true` ($1$) at the test
  sample.
- `Papers.arxiv_2511_12718.pNML_and_pNML2_regret_eq_log_two_of_exists_ne`,
  `Papers.arxiv_2511_12718.pNML_and_pNML2_regret_eq_log_two`,
  `Papers.arxiv_2511_12718.pNML_and_pNML2_regret_eq_log_two_real`,
  `Papers.arxiv_2511_12718.pNML_and_pNML2_regret_eq_log_two_fin`,
  `Papers.arxiv_2511_12718.pNML_and_pNML2_regret_eq_log_two_of_card_gt`: Theorem 10, proving
  constant regret $\log 2$ on `oneUniqueValueClass` at $y^N = 0^N$ for $N$ distinct features
  whenever at least one unseen feature value $\theta_0 \in X$ exists (including infinite spaces,
  $\mathbb{R}$, and finite feature spaces with $|X| \ge N + 1$).

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/pNMLs_comparison.tex` (`\label{theorem_pNMLs_fail}`, lines 38–41) and
  `appendix_sections/stochastic_hypothesis_class.tex` (lines 54–58):
  `pNML_and_pNML2_regret_eq_log_two_of_exists_ne`, `pNML_and_pNML2_regret_eq_log_two`,
  `pNML_and_pNML2_regret_eq_log_two_of_card_gt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Finset

/-- Binary outcome sequence of length $n + 1$ equal to `false` ($0$) on the first $n$ training
samples and `true` ($1$) at the final test coordinate `Fin.last n`. -/
@[expose]
def zerosLastTrue (n : ℕ) : Fin (n + 1) → Bool := fun t ↦ decide (t = Fin.last n)

theorem zerosLastTrue_def (n : ℕ) : zerosLastTrue n = fun t ↦ decide (t = Fin.last n) := rfl

@[simp] theorem zerosLastTrue_apply (n : ℕ) (t : Fin (n + 1)) :
    zerosLastTrue n t = decide (t = Fin.last n) := rfl

private lemma oneUnique_mjl_and_mle_eq_one {n : ℕ} {X : Type*} (x : Fin (n + 1) → X)
    (y : Fin (n + 1) → Bool)
    (hw : ∃ θ : X, ∀ t : Fin (n + 1), y t = by classical exact decide (x t = θ)) :
    maxJointLikelihood (oneUniqueValueClass X) x y = 1 ∧
      mleTestProb (oneUniqueValueClass X) x y = 1 := by
  classical
  obtain ⟨θ, hθ⟩ := hw
  let h : CondHypothesis X Bool := by
    classical exact deterministicHypOfFn (fun z : X ↦ decide (z = θ))
  have hm : h ∈ oneUniqueValueClass X := mem_oneUniqueValueClass_iff.mpr ⟨θ, rfl⟩
  have hval : ∀ t, (h (x t)).weights (y t) = 1 := fun t ↦ by
    dsimp only [h]; rw [hθ t, deterministicHypOfFn_weights_apply]; simp
  have hp : ∏ t : Fin (n + 1), (h (x t)).weights (y t) = 1 := prod_eq_one fun t _ ↦ hval t
  have hs {S : Set ℝ} (h1 : (1 : ℝ) ∈ S) (hle : ∀ r ∈ S, r ≤ 1) : sSup S = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ hle) (le_csSup ⟨1, hle⟩ h1)
  have hmjl : maxJointLikelihood (oneUniqueValueClass X) x y = 1 :=
    maxJointLikelihood_def _ _ _ ▸ hs ⟨h, hm, hp⟩ fun _ ⟨h', _, hr⟩ ↦ hr ▸ prod_le_one₀
      (fun t _ ↦ (h' (x t)).weights_nonneg _)
      (fun t _ ↦ stdSimplex_weights_le_one (h' (x t)) _)
  refine ⟨hmjl, ?_⟩; rw [mleTestProb_def, hmjl]
  exact hs ⟨h, ⟨hm, hp⟩, hval (Fin.last n)⟩
    (by rintro _ ⟨h', _, rfl⟩; exact stdSimplex_weights_le_one (h' (x (Fin.last n))) _)

private lemma oneUnique_zeros_witness {n : ℕ} {X : Type*} (x : Fin (n + 1) → X)
    (hθ : ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀) :
    maxJointLikelihood (oneUniqueValueClass X) x (fun _ ↦ false) = 1 ∧
      mleTestProb (oneUniqueValueClass X) x (fun _ ↦ false) = 1 := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hθ
  exact oneUnique_mjl_and_mle_eq_one x _ ⟨θ₀, fun t ↦ by simp [hθ₀ t]⟩

private lemma exists_ne_of_infinite {n : ℕ} {X : Type*} [Infinite X] (x : Fin (n + 1) → X) :
    ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀ := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := Infinite.exists_notMem_finset (univ.image x)
  exact ⟨θ₀, fun t h ↦ hθ₀ (mem_image.mpr ⟨t, mem_univ t, h⟩)⟩

/-- Whenever $X$ contains at least one feature value $\theta_0$ not appearing in $x^N$, the
all-zeros sequence $y^N = 0^N$ attains maximum joint likelihood $1$ over
`oneUniqueValueClass X`. -/
theorem maxJointLikelihood_oneUniqueValueClass_zeros_of_exists_ne {n : ℕ} {X : Type*}
    (x : Fin (n + 1) → X) (hθ : ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀) :
    maxJointLikelihood (oneUniqueValueClass X) x (fun _ ↦ false) = 1 :=
  (oneUnique_zeros_witness x hθ).1

/-- Whenever $X$ contains at least one feature value $\theta_0$ not appearing in $x^N$, the
test-point MLE likelihood on $y^N = 0^N$ over `oneUniqueValueClass X` equals $1$. -/
theorem mleTestProb_oneUniqueValueClass_zeros_of_exists_ne {n : ℕ} {X : Type*}
    (x : Fin (n + 1) → X) (hθ : ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀) :
    mleTestProb (oneUniqueValueClass X) x (fun _ ↦ false) = 1 :=
  (oneUnique_zeros_witness x hθ).2

/-- On an infinite feature space $X$, the all-zeros sequence $y^N = 0^N$ attains maximum joint
likelihood $1$ over `oneUniqueValueClass X`. -/
theorem maxJointLikelihood_oneUniqueValueClass_zeros {n : ℕ} {X : Type*} [Infinite X]
    (x : Fin (n + 1) → X) : maxJointLikelihood (oneUniqueValueClass X) x (fun _ ↦ false) = 1 :=
  maxJointLikelihood_oneUniqueValueClass_zeros_of_exists_ne x (exists_ne_of_infinite x)

/-- On an infinite feature space $X$, the test-point MLE likelihood on $y^N = 0^N$ over
`oneUniqueValueClass X` equals $1$. -/
theorem mleTestProb_oneUniqueValueClass_zeros {n : ℕ} {X : Type*} [Infinite X]
    (x : Fin (n + 1) → X) : mleTestProb (oneUniqueValueClass X) x (fun _ ↦ false) = 1 :=
  mleTestProb_oneUniqueValueClass_zeros_of_exists_ne x (exists_ne_of_infinite x)

/-- When $x : \mathrm{Fin}\,(n + 1) \to X$ is injective, `zerosLastTrue n` attains maximum joint
likelihood $1$ over `oneUniqueValueClass X` at $\theta = x_N$. -/
theorem maxJointLikelihood_oneUniqueValueClass_zerosLastTrue {n : ℕ} {X : Type*}
    {x : Fin (n + 1) → X} (hx : Function.Injective x) :
    maxJointLikelihood (oneUniqueValueClass X) x (zerosLastTrue n) = 1 :=
  (oneUnique_mjl_and_mle_eq_one x (zerosLastTrue n)
    ⟨x (Fin.last n), fun t ↦ by classical simp [zerosLastTrue_apply, hx.eq_iff]⟩).1

/-- When $x : \mathrm{Fin}\,(n + 1) \to X$ is injective, the test-point MLE likelihood on
`zerosLastTrue n` over `oneUniqueValueClass X` equals $1$. -/
theorem mleTestProb_oneUniqueValueClass_zerosLastTrue {n : ℕ} {X : Type*}
    {x : Fin (n + 1) → X} (hx : Function.Injective x) :
    mleTestProb (oneUniqueValueClass X) x (zerosLastTrue n) = 1 :=
  (oneUnique_mjl_and_mle_eq_one x (zerosLastTrue n)
    ⟨x (Fin.last n), fun t ↦ by classical simp [zerosLastTrue_apply, hx.eq_iff]⟩).2

/-- Both `pNML` and `pNML-2` assign probability $1 / 2$ to `false` ($0$) at the test point when
$y^N = 0^N$, $x^N$ consists of $N$ distinct features, and $X$ contains at least one unseen
feature value $\theta_0$. -/
theorem pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_of_exists_ne {n : ℕ} {X : Type*}
    {x : Fin (n + 1) → X} (hx : Function.Injective x)
    (hθ : ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀) :
    pNMLProb (oneUniqueValueClass X) x (fun _ ↦ false) false = 1 / 2 ∧
      pNML2Prob (oneUniqueValueClass X) x (fun _ ↦ false) false = 1 / 2 := by
  have h0 : (fun t : Fin (n + 1) ↦ if t = Fin.last n then false else false) = fun _ ↦ false :=
    funext fun _ ↦ by simp
  have h1 : (fun t : Fin (n + 1) ↦ if t = Fin.last n then true else false) = zerosLastTrue n :=
    funext fun t ↦ by simp [zerosLastTrue_apply]
  refine ⟨?_, ?_⟩
  · rw [pNMLProb_def]; dsimp only; rw [Fintype.sum_bool, h0, h1,
      mleTestProb_oneUniqueValueClass_zeros_of_exists_ne x hθ,
      mleTestProb_oneUniqueValueClass_zerosLastTrue hx]; norm_num
  · rw [pNML2Prob_def]; dsimp only; rw [Fintype.sum_bool, h0, h1,
      maxJointLikelihood_oneUniqueValueClass_zeros_of_exists_ne x hθ,
      maxJointLikelihood_oneUniqueValueClass_zerosLastTrue hx]; norm_num

/-- Both `pNML` and `pNML-2` assign probability $1 / 2$ to `true` ($1$) at the test point when
$y^N = 0^N$, $x^N$ consists of $N$ distinct features, and $X$ contains at least one unseen
feature value $\theta_0$. -/
theorem pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_true {n : ℕ} {X : Type*}
    {x : Fin (n + 1) → X} (hx : Function.Injective x)
    (hθ : ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀) :
    pNMLProb (oneUniqueValueClass X) x (fun _ ↦ false) true = 1 / 2 ∧
      pNML2Prob (oneUniqueValueClass X) x (fun _ ↦ false) true = 1 / 2 := by
  have h0 : (fun t : Fin (n + 1) ↦ if t = Fin.last n then false else false) = fun _ ↦ false :=
    funext fun _ ↦ by simp
  have h1 : (fun t : Fin (n + 1) ↦ if t = Fin.last n then true else false) = zerosLastTrue n :=
    funext fun t ↦ by simp [zerosLastTrue_apply]
  refine ⟨?_, ?_⟩
  · rw [pNMLProb_def]; dsimp only; rw [Fintype.sum_bool, h0, h1,
      mleTestProb_oneUniqueValueClass_zeros_of_exists_ne x hθ,
      mleTestProb_oneUniqueValueClass_zerosLastTrue hx]; norm_num
  · rw [pNML2Prob_def]; dsimp only; rw [Fintype.sum_bool, h0, h1,
      maxJointLikelihood_oneUniqueValueClass_zeros_of_exists_ne x hθ,
      maxJointLikelihood_oneUniqueValueClass_zerosLastTrue hx]; norm_num

/-- Both `pNML` and `pNML-2` assign probability $1 / 2$ to `false` ($0$) at the test point when
$y^N = 0^N$ and $x^N$ consists of $N$ distinct features in an infinite feature space $X$. -/
theorem pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros {n : ℕ} {X : Type*} [Infinite X]
    {x : Fin (n + 1) → X} (hx : Function.Injective x) :
    pNMLProb (oneUniqueValueClass X) x (fun _ ↦ false) false = 1 / 2 ∧
      pNML2Prob (oneUniqueValueClass X) x (fun _ ↦ false) false = 1 / 2 :=
  pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_of_exists_ne hx (exists_ne_of_infinite x)

/-- **Theorem 10**: for the $1$-unique-value hypothesis class on
any feature space $X$ containing an unseen feature value $\theta_0$ outside $x^N$, both `pNML`
and `pNML-2` suffer constant regret $\log 2$ on the all-zeros outcome sequence $y^N = 0^N$
whenever $x^N$ contains $N$ distinct values. -/
theorem pNML_and_pNML2_regret_eq_log_two_of_exists_ne {n : ℕ} {X : Type*}
    {x : Fin (n + 1) → X} (hx : Function.Injective x)
    (hθ : ∃ θ₀ : X, ∀ t : Fin (n + 1), x t ≠ θ₀) :
    pNMLRegret (oneUniqueValueClass X) x (fun _ ↦ false) = Real.log 2 ∧
      pNML2Regret (oneUniqueValueClass X) x (fun _ ↦ false) = Real.log 2 := by
  obtain ⟨hp1, hp2⟩ := pNMLProb_and_pNML2Prob_oneUniqueValueClass_zeros_of_exists_ne hx hθ
  exact ⟨by rw [pNMLRegret_def, mleTestProb_oneUniqueValueClass_zeros_of_exists_ne x hθ, hp1];
             norm_num,
    by rw [pNML2Regret_def, maxJointLikelihood_oneUniqueValueClass_zeros_of_exists_ne x hθ, hp2];
       norm_num⟩

/-- **Theorem 10**: for the $1$-unique-value hypothesis class on
any infinite feature space $X$, both `pNML` and `pNML-2` suffer constant regret $\log 2$ on the
all-zeros outcome sequence $y^N = 0^N$ whenever $x^N$ contains $N$ distinct values. -/
theorem pNML_and_pNML2_regret_eq_log_two {n : ℕ} {X : Type*} [Infinite X]
    {x : Fin (n + 1) → X} (hx : Function.Injective x) :
    pNMLRegret (oneUniqueValueClass X) x (fun _ ↦ false) = Real.log 2 ∧
      pNML2Regret (oneUniqueValueClass X) x (fun _ ↦ false) = Real.log 2 :=
  pNML_and_pNML2_regret_eq_log_two_of_exists_ne hx (exists_ne_of_infinite x)

/-- Concrete instantiation of Theorem 10 (`pNML_and_pNML2_regret_eq_log_two`) on
$X = \mathbb{R}$. -/
theorem pNML_and_pNML2_regret_eq_log_two_real {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) :
    pNMLRegret (oneUniqueValueClass ℝ) x (fun _ ↦ false) = Real.log 2 ∧
      pNML2Regret (oneUniqueValueClass ℝ) x (fun _ ↦ false) = Real.log 2 :=
  pNML_and_pNML2_regret_eq_log_two hx

/-- Concrete finite-space instantiation of Theorem 10
(`pNML_and_pNML2_regret_eq_log_two_of_exists_ne`) on $X = \mathrm{Fin}\,(N + 1)$ with
$x = \mathrm{Fin.castSucc}$, showing constant regret $\log 2$ already holds on finite feature
spaces of size $N + 1$. -/
theorem pNML_and_pNML2_regret_eq_log_two_fin (n : ℕ) :
    pNMLRegret (oneUniqueValueClass (Fin (n + 2))) Fin.castSucc (fun _ ↦ false) = Real.log 2 ∧
      pNML2Regret (oneUniqueValueClass (Fin (n + 2))) Fin.castSucc (fun _ ↦ false) = Real.log 2 :=
  pNML_and_pNML2_regret_eq_log_two_of_exists_ne (Fin.castSucc_injective _)
    ⟨Fin.last (n + 1), fun t ↦ Fin.castSucc_ne_last t⟩

/-- General finite feature-space instantiation of Theorem 10: whenever $|X| \ge N + 1$ and
$x : \mathrm{Fin}\,N \to X$ is injective ($N = n + 1$), both `pNML` and `pNML-2` suffer regret
$\log 2$ on $y^N = 0^N$. -/
theorem pNML_and_pNML2_regret_eq_log_two_of_card_gt {n : ℕ} {X : Type*} [Fintype X]
    (hcard : n + 1 < Fintype.card X) {x : Fin (n + 1) → X} (hx : Function.Injective x) :
    pNMLRegret (oneUniqueValueClass X) x (fun _ ↦ false) = Real.log 2 ∧
      pNML2Regret (oneUniqueValueClass X) x (fun _ ↦ false) = Real.log 2 := by
  classical
  have himg : (univ.image x).card < (univ : Finset X).card :=
    (card_image_le.trans_eq (Fintype.card_fin _)).trans_lt hcard
  obtain ⟨θ₀, _, hθ₀⟩ := exists_mem_notMem_of_card_lt_card himg
  exact pNML_and_pNML2_regret_eq_log_two_of_exists_ne hx
    ⟨θ₀, fun t h ↦ hθ₀ (mem_image.mpr ⟨t, mem_univ t, h⟩)⟩

end Papers.arxiv_2511_12718
