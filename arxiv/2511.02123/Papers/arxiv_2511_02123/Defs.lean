module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02123.AuxiliaryBounds
public import Papers.arxiv_2511_02123.DecouplingCoefficient

/-!
# Contextual Bandit Posterior, Log-Partition Potentials, and Regret Definitions

Shared core definitions and algebraic/centering APIs for Variance-Aware Feel-Good Thompson
Sampling (`FGTS-VA`) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.maxActReward`: context-action supremum reward
  $\sup_{a \in \mathcal{A}_t} f(x_t, a)$ on available action set $\mathcal{A}_t$.
* `Papers.arxiv_2511_02123.sqLossDiff`, `Papers.arxiv_2511_02123.leastSqErr`,
  `Papers.arxiv_2511_02123.feelGoodTerm`: centered squared-loss difference
  $\Delta L(f, x, a, r)$, squared prediction error $\mathrm{LS}_t(f)$, and centered feel-good
  exploration term $\mathrm{FG}_t(f)$ (Section 6, lines 390–393).
* `Papers.arxiv_2511_02123.fgtsVaRawPotential`,
  `Papers.arxiv_2511_02123.fgtsVaCenteredPotential`,
  `Papers.arxiv_2511_02123.fgtsVaPosterior`: observable posterior distribution of Algorithm 1
  (Section 4, Eq. (4.1)) and its exact invariance under ground-truth centering
  `fgtsVaPosterior_eq_centered` (Section 6, Eq. (6.1)).
* `Papers.arxiv_2511_02123.logPartitionStep`, `Papers.arxiv_2511_02123.logPartitionMax`:
  expected log-partition potential $Z_t$ and horizon envelope $Z = 1 \vee \max_t Z_t$
  (Appendix B, Eqs. (B.1)–(B.2)).
* `Papers.arxiv_2511_02123.HasCondDistrib`, `Papers.arxiv_2511_02123.banditRegret`:
  measure-theoretic conditional posterior-sampling law and cumulative contextual bandit regret
  $\mathrm{Regret}(T)$ (Section 3.1, Section 4 Algorithm 1).

## Source correspondence

* `camera_ready.tex`:
  * Section 3.1 (lines 238–246): `maxActReward`, `banditRegret` (correcting the print typo
    $a_t^*$ to $a_t$ in the subtracted term at line 243, matching line 633).
  * Section 4, Algorithm 1 & Eq. (4.1) (`\label{alg:FGTSVA}`,
    lines 297–315): `fgtsVaRawPotential`, `fgtsVaPosterior`, `HasCondDistrib`.
  * Section 6, Eq. (6.1) (`\label{eq:posterior_equiv}`, lines 390–397):
    `sqLossDiff`, `leastSqErr`, `feelGoodTerm`, `fgtsVaCenteredPotential`,
    `fgtsVaPosterior_eq_centered`.
  * Appendix B, Eqs. (B.1)–(B.2) (`\label{eq:def_Zt}`, lines 608–611):
    `logPartitionStep`, `logPartitionMax`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Action-Set Maxima and Centered Bandit Quantities -/

section BanditQuantities

variable {𝒳 𝒜 : Type*}

/-- Supremum reward $\sup_{a \in A} f(x, a)$ over an available action subset `A : Set 𝒜` at
context `x : 𝒳`. -/
noncomputable def maxActReward (actSet : Set 𝒜) (f : 𝒳 × 𝒜 → ℝ) (x : 𝒳) : ℝ :=
  sSup ((fun act ↦ f (x, act)) '' actSet)

/-- Unfolding lemma for `maxActReward`. -/
theorem maxActReward_def (actSet : Set 𝒜) (f : 𝒳 × 𝒜 → ℝ) (x : 𝒳) :
    maxActReward actSet f x = sSup ((fun act ↦ f (x, act)) '' actSet) := by
  rfl

/-- For any `[0, 1]`-bounded function `f` (`∀ z, f z ∈ [0, 1]`) and `act ∈ actSet`,
`f (x, act) ≤ maxActReward actSet f x`. -/
theorem le_maxActReward_of_mem {actSet : Set 𝒜} {f : 𝒳 × 𝒜 → ℝ}
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (x : 𝒳) {act : 𝒜} (hact : act ∈ actSet) :
    f (x, act) ≤ maxActReward actSet f x := by
  rw [maxActReward_def]
  refine le_csSup ⟨1, ?_⟩ ⟨act, hact, rfl⟩
  rintro _ ⟨b, _, rfl⟩
  exact (hf (x, b)).2

/-- `maxActReward` lies in `[0, 1]` whenever `actSet` is nonempty and `f` maps into `[0, 1]`. -/
theorem maxActReward_mem_Icc {actSet : Set 𝒜} (hne : actSet.Nonempty) {f : 𝒳 × 𝒜 → ℝ}
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (x : 𝒳) :
    maxActReward actSet f x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a₀, ha₀⟩ := hne
  refine ⟨?_, ?_⟩
  · exact (hf (x, a₀)).1.trans (le_maxActReward_of_mem hf x ha₀)
  · rw [maxActReward_def]
    refine csSup_le ⟨f (x, a₀), a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨b, _, rfl⟩
    exact (hf (x, b)).2

/-- When `act ∈ actSet` maximizes `b ↦ f (x, b)` on `actSet`, `maxActReward` equals `f (x, act)`. -/
theorem maxActReward_eq_of_isMaxOn {actSet : Set 𝒜} {f : 𝒳 × 𝒜 → ℝ} {x : 𝒳} {act : 𝒜}
    (hact : act ∈ actSet) (hmax : IsMaxOn (fun b ↦ f (x, b)) actSet act) :
    maxActReward actSet f x = f (x, act) := by
  rw [maxActReward_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨f (x, act), act, hact, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hmax hb
  · exact le_csSup ⟨f (x, act), by rintro _ ⟨b, hb, rfl⟩; exact hmax hb⟩ ⟨act, hact, rfl⟩

/-- `1`-Lipschitz continuity of `maxActReward` with respect to uniform bounds on `actSet`. -/
theorem abs_maxActReward_sub_le {actSet : Set 𝒜} (hne : actSet.Nonempty)
    {f₁ f₂ : 𝒳 × 𝒜 → ℝ} (hf₁ : ∀ z, f₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : ∀ z, f₂ z ∈ Set.Icc (0 : ℝ) 1) {x : 𝒳} {δ : ℝ}
    (hclose : ∀ act ∈ actSet, |f₁ (x, act) - f₂ (x, act)| ≤ δ) :
    |maxActReward actSet f₁ x - maxActReward actSet f₂ x| ≤ δ := by
  obtain ⟨a₀, ha₀⟩ := hne
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, maxActReward_def]
    refine csSup_le ⟨f₁ (x, a₀), a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    linarith [(abs_sub_le_iff.mp (hclose b hb)).1, le_maxActReward_of_mem hf₂ x hb]
  · rw [sub_le_iff_le_add, maxActReward_def]
    refine csSup_le ⟨f₂ (x, a₀), a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    linarith [(abs_sub_le_iff.mp (hclose b hb)).2, le_maxActReward_of_mem hf₁ x hb]

/-- Centered squared-loss difference
$\Delta L(f, x, a, r) = (r - f(x, a))^2 - (r - f_*(x, a))^2$. -/
def sqLossDiff (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) (r : ℝ) : ℝ :=
  (r - f (x, a)) ^ 2 - (r - f_star (x, a)) ^ 2

/-- Unfolding lemma for `sqLossDiff`. -/
theorem sqLossDiff_def (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) (r : ℝ) :
    sqLossDiff f f_star x a r = (r - f (x, a)) ^ 2 - (r - f_star (x, a)) ^ 2 := by
  rfl

@[simp, grind =]
theorem sqLossDiff_self (f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) (r : ℝ) :
    sqLossDiff f_star f_star x a r = 0 := by
  simp [sqLossDiff]

/-- Squared prediction error $\mathrm{LS}_t(f) = (f(x, a) - f_*(x, a))^2$. -/
def leastSqErr (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) : ℝ :=
  (f (x, a) - f_star (x, a)) ^ 2

/-- Unfolding lemma for `leastSqErr`. -/
theorem leastSqErr_def (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) :
    leastSqErr f f_star x a = (f (x, a) - f_star (x, a)) ^ 2 := by
  rfl

@[simp, grind =]
theorem leastSqErr_self (f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) :
    leastSqErr f_star f_star x a = 0 := by
  simp [leastSqErr]

theorem leastSqErr_nonneg (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) :
    0 ≤ leastSqErr f f_star x a := by
  exact sq_nonneg _

theorem leastSqErr_le_one {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f f_star : 𝒳 × 𝒜 → ℝ} (hf : f ∈ ℱ) (hf_star : f_star ∈ ℱ) (x : 𝒳) (a : 𝒜) :
    leastSqErr f f_star x a ≤ 1 := by
  exact sq_sub_le_one_of_mem hℱ hf hf_star (x, a)

/-- Algebraic decomposition of `sqLossDiff` under additive noise `r = f_star (x, a) + eps`:
`sqLossDiff f f_star x a (f_star (x, a) + eps) = leastSqErr f f_star x a -`
`2 * eps * (f (x, a) - f_star (x, a))`. -/
theorem sqLossDiff_add_noise (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) (eps : ℝ) :
    sqLossDiff f f_star x a (f_star (x, a) + eps) =
      leastSqErr f f_star x a - 2 * eps * (f (x, a) - f_star (x, a)) := by
  simp only [sqLossDiff, leastSqErr]
  ring

/-- Pointwise bound on `sqLossDiff` for `[0, 1]`-bounded functions:
`|sqLossDiff f f_star x a r| ≤ 1 + 2 * |r|`. -/
theorem abs_sqLossDiff_le {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f f_star : 𝒳 × 𝒜 → ℝ} (hf : f ∈ ℱ) (hf_star : f_star ∈ ℱ) (x : 𝒳) (a : 𝒜) (r : ℝ) :
    |sqLossDiff f f_star x a r| ≤ 1 + 2 * |r| := by
  rw [sqLossDiff_def]
  obtain ⟨hf0, hf1⟩ := hℱ f hf (x, a)
  obtain ⟨hs0, hs1⟩ := hℱ f_star hf_star (x, a)
  have hd_le := abs_sub_le_one_of_mem hℱ hf hf_star (x, a)
  have hrew : (r - f (x, a)) ^ 2 - (r - f_star (x, a)) ^ 2 =
      (f (x, a) ^ 2 - f_star (x, a) ^ 2) - 2 * r * (f (x, a) - f_star (x, a)) := by ring
  have hsq_diff : |f (x, a) ^ 2 - f_star (x, a) ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have htri := abs_sub (f (x, a) ^ 2 - f_star (x, a) ^ 2) (2 * r * (f (x, a) - f_star (x, a)))
  have hmul_r : |2 * r * (f (x, a) - f_star (x, a))| ≤ 2 * |r| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg r]
  rw [hrew]
  linarith

/-- Centered feel-good exploration term
$\mathrm{FG}_t(f) = \sup_{a \in \mathcal{A}_t} f(x_t, a) -$
$\sup_{a \in \mathcal{A}_t} f_*(x_t, a)$. -/
noncomputable def feelGoodTerm (actSet : Set 𝒜) (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) : ℝ :=
  maxActReward actSet f x - maxActReward actSet f_star x

/-- Unfolding lemma for `feelGoodTerm`. -/
theorem feelGoodTerm_def (actSet : Set 𝒜) (f f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) :
    feelGoodTerm actSet f f_star x = maxActReward actSet f x - maxActReward actSet f_star x := by
  rfl

@[simp, grind =]
theorem feelGoodTerm_self (actSet : Set 𝒜) (f_star : 𝒳 × 𝒜 → ℝ) (x : 𝒳) :
    feelGoodTerm actSet f_star f_star x = 0 := by
  simp [feelGoodTerm]

theorem abs_feelGoodTerm_le_one {actSet : Set 𝒜} (hne : actSet.Nonempty)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f f_star : 𝒳 × 𝒜 → ℝ} (hf : f ∈ ℱ) (hf_star : f_star ∈ ℱ) (x : 𝒳) :
    |feelGoodTerm actSet f f_star x| ≤ 1 := by
  rw [feelGoodTerm_def]
  obtain ⟨h10, h11⟩ := maxActReward_mem_Icc hne (hℱ f hf) x
  obtain ⟨h20, h21⟩ := maxActReward_mem_Icc hne (hℱ f_star hf_star) x
  rw [abs_le]
  constructor <;> linarith

theorem neg_le_feelGoodTerm_of_abs_sub_le {actSet : Set 𝒜} (hne : actSet.Nonempty)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ)
    {f f_star : 𝒳 × 𝒜 → ℝ} (hf : f ∈ ℱ) (hf_star : f_star ∈ ℱ)
    {x : 𝒳} {δ : ℝ}
    (hclose : ∀ act ∈ actSet, |f (x, act) - f_star (x, act)| ≤ δ) :
    -δ ≤ feelGoodTerm actSet f f_star x := by
  have habs := abs_maxActReward_sub_le hne (hℱ f hf) (hℱ f_star hf_star) hclose
  rw [feelGoodTerm_def]
  linarith [(abs_le.mp habs).1]

end BanditQuantities

/-! ### FGTS-VA Posterior, Ground-Truth Centering Invariance, and Log-Partition Potentials -/

section PosteriorAndRegret

variable {𝒳 𝒜 Ω : Type*}

/-- Observable negative log-density potential of the variance-aware Feel-Good Thompson Sampling
posterior:
$\sum_{s < t} \eta_s (r_s - f(x_s, a_s))^2 - \lambda_t \sup_{a \in \mathcal{A}_t} f(x_t, a)$,
which depends only on observable history and requires no knowledge of $f_*$. -/
noncomputable def fgtsVaRawPotential {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (f : ℱ) : ℝ :=
  (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
    (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
      f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2) -
  feelGoodCoeff c alpha sigma t.1 * maxActReward (actSet t (x t ω)) f.1 (x t ω)

/-- Unfolding lemma for `fgtsVaRawPotential`. -/
theorem fgtsVaRawPotential_def {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (f : ℱ) :
    fgtsVaRawPotential alpha c sigma actSet x a r t ω f =
      (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
          f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2) -
      feelGoodCoeff c alpha sigma t.1 * maxActReward (actSet t (x t ω)) f.1 (x t ω) := by
  rfl

/-- Centered negative log-density potential:
$\sum_{s < t} \eta_s \Delta L(f, x_s, a_s, r_s) - \lambda_t \mathrm{FG}_t(f)$. -/
noncomputable def fgtsVaCenteredPotential {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (f : ℱ) : ℝ :=
  (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
    sqLossDiff f.1 f_star.1
      (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
      (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
      (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
  feelGoodCoeff c alpha sigma t.1 *
    feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)

/-- Unfolding lemma for `fgtsVaCenteredPotential`. -/
theorem fgtsVaCenteredPotential_def {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (f : ℱ) :
    fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f =
      (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        sqLossDiff f.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
          (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
          (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
      feelGoodCoeff c alpha sigma t.1 *
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω) := by
  rfl

@[simp, grind =]
theorem fgtsVaCenteredPotential_self {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) :
    fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f_star = 0 := by
  simp [fgtsVaCenteredPotential]

/-- The raw potential differs from the centered analysis potential by an additive baseline
independent of `f : ℱ`. -/
theorem fgtsVaRawPotential_eq_centered_add {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (f : ℱ) :
    fgtsVaRawPotential alpha c sigma actSet x a r t ω f =
      fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f +
        ((∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
            (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
              f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
                a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2) -
          feelGoodCoeff c alpha sigma t.1 *
            maxActReward (actSet t (x t ω)) f_star.1 (x t ω)) := by
  simp only [fgtsVaRawPotential, fgtsVaCenteredPotential, sqLossDiff, feelGoodTerm]
  have hsum :
      ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
          f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2 =
      (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        ((r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
            f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2 -
          (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
            f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2)) +
      ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
          f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
            a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Uniform bound in `f : ℱ` on `fgtsVaCenteredPotential` at any fixed sample point `ω`. -/
theorem abs_fgtsVaCenteredPotential_le {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty) (f : ℱ) :
    |fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f| ≤
      (∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
        (1 + 2 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|)) +
      |feelGoodCoeff c alpha sigma t.1| := by
  rw [fgtsVaCenteredPotential_def]
  have h1 : |∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
      sqLossDiff f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)| ≤
      ∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
        (1 + 2 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_sqLossDiff_le hℱ f.2 f_star.2 _ _ _) (abs_nonneg _)
  have h2 : |feelGoodCoeff c alpha sigma t.1 *
      feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)| ≤
      |feelGoodCoeff c alpha sigma t.1| := by
    rw [abs_mul]
    have hfg := abs_feelGoodTerm_le_one hact_ne hℱ f.2 f_star.2 (x t ω)
    nlinarith [abs_nonneg (feelGoodCoeff c alpha sigma t.1)]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Posterior distribution $p_t(\cdot \mid S_{t-1}, x_t)$ of `FGTS-VA`:
exponential-weights update of prior `p₀` with observable loss `fgtsVaRawPotential`. -/
noncomputable def fgtsVaPosterior {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (p₀ : Measure ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) : Measure ℱ :=
  expWeightsUpdate p₀ 1 (fgtsVaRawPotential alpha c sigma actSet x a r t ω)

/-- Unfolding lemma for `fgtsVaPosterior`. -/
theorem fgtsVaPosterior_def {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (p₀ : Measure ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) :
    fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω =
      expWeightsUpdate p₀ 1 (fgtsVaRawPotential alpha c sigma actSet x a r t ω) := by
  rfl

/-- **Posterior Centering Equivalence**:
because subtracting the ground-truth baseline shifts the potential by a constant independent of
`f : ℱ`, `fgtsVaPosterior` coincides identically with `expWeightsUpdate p₀ 1` applied to
`fgtsVaCenteredPotential`. -/
theorem fgtsVaPosterior_eq_centered {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty)
    (hmeas_cent : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω =
      expWeightsUpdate p₀ 1 (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) := by
  set U := fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω
  set C := (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
      (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
        f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
          a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2) -
    feelGoodCoeff c alpha sigma t.1 * maxActReward (actSet t (x t ω)) f_star.1 (x t ω)
  have hraw_eq : fgtsVaRawPotential alpha c sigma actSet x a r t ω = fun f ↦ U f + C := by
    ext f
    exact fgtsVaRawPotential_eq_centered_add f_star alpha c sigma actSet x a r t ω f
  have hM : ∀ᵐ f ∂p₀, |U f| ≤
      (∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
        (1 + 2 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|)) +
      |feelGoodCoeff c alpha sigma t.1| :=
    ae_of_all p₀ fun f ↦ abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r
      t ω hact_ne f
  have hexpU : Integrable (fun f ↦ Real.exp (-1 * U f)) p₀ :=
    InformationTheory.integrable_exp_mul_of_ae_abs_le hmeas_cent hM (-1)
  have hprobU : IsProbabilityMeasure (expWeightsUpdate p₀ 1 U) :=
    InformationTheory.isProbabilityMeasure_expWeightsUpdate hexpU
  rw [fgtsVaPosterior_def, hraw_eq, ← InformationTheory.expWeightsUpdate_expWeightsUpdate hexpU,
    InformationTheory.expWeightsUpdate_const]

/-- `fgtsVaPosterior` is a probability measure on `ℱ` at every sample point `ω`. -/
theorem isProbabilityMeasure_fgtsVaPosterior {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty)
    (hmeas_cent : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    IsProbabilityMeasure (fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) := by
  rw [fgtsVaPosterior_eq_centered hℱ f_star alpha c sigma actSet x a r t ω hact_ne hmeas_cent]
  exact InformationTheory.isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hmeas_cent
    (ae_of_all p₀ fun f ↦ abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r
      t ω hact_ne f) 1

/-- Step-`t` expected negative log-partition potential $Z_t$. -/
noncomputable def logPartitionStep {mΩ : MeasurableSpace Ω}
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (P : @Measure Ω mΩ) (p₀ : Measure ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) : ℝ :=
  -∫ ω, Real.log (∫ f : ℱ,
    Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ∂P

/-- Unfolding lemma for `logPartitionStep`. -/
theorem logPartitionStep_def {mΩ : MeasurableSpace Ω}
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (P : @Measure Ω mΩ) (p₀ : Measure ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t =
      -∫ ω, Real.log (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ∂P := by
  rfl

/-- Horizon log-partition envelope $Z = 1 \vee \max_{t \in [T]} Z_t$. -/
noncomputable def logPartitionMax {mΩ : MeasurableSpace Ω}
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (P : @Measure Ω mΩ) (p₀ : Measure ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin T)).fold max 1
    (fun t ↦ logPartitionStep P p₀ f_star alpha c sigma actSet x a r t)

/-- `1 ≤ logPartitionMax`. -/
theorem one_le_logPartitionMax {mΩ : MeasurableSpace Ω}
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (P : @Measure Ω mΩ) (p₀ : Measure ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ) :
    1 ≤ logPartitionMax P p₀ f_star alpha c sigma actSet x a r := by
  rw [logPartitionMax, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- `logPartitionStep ... t ≤ logPartitionMax`. -/
theorem logPartitionStep_le_logPartitionMax {mΩ : MeasurableSpace Ω}
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (P : @Measure Ω mΩ) (p₀ : Measure ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ) (t : Fin T) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤
      logPartitionMax P p₀ f_star alpha c sigma actSet x a r := by
  rw [logPartitionMax, Finset.le_fold_max]
  exact Or.inr ⟨t, Finset.mem_univ t, le_rfl⟩

/-- `logPartitionMax ≤ B` iff `1 ≤ B` and `∀ t, logPartitionStep ... t ≤ B`. -/
@[simp, grind =]
theorem logPartitionMax_le_iff {mΩ : MeasurableSpace Ω}
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    (P : @Measure Ω mΩ) (p₀ : Measure ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ) {B : ℝ} :
    logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤ B ↔
      1 ≤ B ∧ ∀ t : Fin T, logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤ B := by
  rw [logPartitionMax, Finset.fold_max_le]
  simp

/-- Measure-theoretic regular conditional distribution relation: `Y : Ω → β` has conditional
distribution `κ : Ω → Measure β` given a sub-`σ`-algebra `H ≤ mΩ` under `P` if `Y` is measurable
and `P (A ∩ Y ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂P` for all `A ∈ H` and measurable `B ⊆ β`. -/
def HasCondDistrib {β : Type*} (H : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] (Y : Ω → β) (κ : Ω → Measure β) (P : @Measure Ω mΩ) : Prop :=
  Measurable Y ∧ ∀ ⦃A : Set Ω⦄, MeasurableSet[H] A → ∀ ⦃B : Set β⦄, MeasurableSet B →
    P (A ∩ Y ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂P

/-- Unfolding lemma for `HasCondDistrib`. -/
theorem hasCondDistrib_iff {β : Type*} (H : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] (Y : Ω → β) (κ : Ω → Measure β) (P : @Measure Ω mΩ) :
    HasCondDistrib H Y κ P ↔
      Measurable Y ∧ ∀ ⦃A : Set Ω⦄, MeasurableSet[H] A → ∀ ⦃B : Set β⦄, MeasurableSet B →
        P (A ∩ Y ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂P := by
  rfl

/-- Cumulative contextual bandit regret
$\mathrm{Regret}(T) = \sum_{t=1}^T [\sup_{a \in \mathcal{A}_t} f_*(x_t, a) - f_*(x_t, a_t)]$. -/
noncomputable def banditRegret {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (f_star : 𝒳 × 𝒜 → ℝ)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (ω : Ω) : ℝ :=
  ∑ t : Fin T, (maxActReward (actSet t (x t ω)) f_star (x t ω) - f_star (x t ω, a t ω))

/-- Unfolding lemma for `banditRegret`. -/
theorem banditRegret_def {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (f_star : 𝒳 × 𝒜 → ℝ)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (ω : Ω) :
    banditRegret actSet f_star x a ω =
      ∑ t : Fin T, (maxActReward (actSet t (x t ω)) f_star (x t ω) - f_star (x t ω, a t ω)) := by
  rfl

@[simp, grind =]
theorem banditRegret_zero (actSet : Fin 0 → 𝒳 → Set 𝒜) (f_star : 𝒳 × 𝒜 → ℝ)
    (x : Fin 0 → Ω → 𝒳) (a : Fin 0 → Ω → 𝒜) (ω : Ω) :
    banditRegret actSet f_star x a ω = 0 := by
  simp [banditRegret]

end PosteriorAndRegret

end Papers.arxiv_2511_02123
