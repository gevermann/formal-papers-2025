module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brune Massoulié, Clément Erignoux, Cristina
   Toninelli, Werner Krauth, "Velocity trapping in the lifted TASEP and the true self-avoiding
   random walk", arXiv:2503.10575 (v1), https://arxiv.org/abs/2503.10575v1, DOI:
   https://doi.org/10.1103/mqdr-x95j. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Nearest-Neighbor Lifted TASEP

Formalization of the nearest-neighbor lifted totally asymmetric simple exclusion process on a
periodic one-dimensional $L$-site lattice $\mathbb{Z}/L\mathbb{Z}$ with $N$ particles (Massoulié,
Erignoux, Toninelli, Krauth, `arXiv:2503.10575v1`, Eqs. (8)–(10) and Fig. 2(c)):

1. **Configuration space (`NNLiftedConfig L N`)**: pairs $c = (\eta, p)$ consisting of an
   occupation configuration $\eta : \mathbb{Z}/L\mathbb{Z} \to \mathrm{Bool}$ with
   $|\{x : \eta(x) = \mathrm{true}\}| = N$ and a pointer site $p \in \mathbb{Z}/L\mathbb{Z}$.
   Each site is in one of four local states (`isRightPointer`, `isLeftPointer`, `isPlainParticle`,
   `isPlainHole`), $|\mathrm{NNLiftedConfig}\ L\ N| = L \binom{L}{N}$, and `uniformNNLifted L N`
   is a probability distribution for $N \le L$.
2. **Local transition rules (Eqs. (8)–(10))**: matrix `nnLiftedMatrix L N α` encoding
   deterministic rightward traversal across adjacent particles (Eq. (8)), deterministic leftward
   traversal across adjacent holes (Eq. (9)), and stochastic particle–hole exchange with pullback
   probability $\alpha$ and forward probability $1 - \alpha$ (Eq. (10)).
3. **Stationarity and doubly-stochastic regimes**: for $0 \le \alpha \le 1$,
   `nnLiftedMatrix L N α` is row-stochastic (`ProbabilityTheory.IsStochasticMatrix`), leaves the
   pointer-orientation-weighted distribution `weightedNNLifted L N α` stationary for
   $0 < N < L$, is doubly stochastic (`doublyStochastic ℝ (NNLiftedConfig L N)`) at $\alpha = 1/2$
   and for $N \in \{0, L\}$, and preserves `uniformNNLifted L N` iff $\alpha = 1/2$ whenever
   $0 < N < L$.
4. **Deterministic cluster-crossing dynamics**: single-step operators `nnStepRight` and
   `nnStepLeft` and their iterates across contiguous blocks of particles and holes, decomposing a
   lifted-TASEP pullback jump into $g$ local steps of Eq. (9).
5. **Concrete configuration witness**: the $L = 10, N = 5$ initial configuration of Fig. 2(c)
   (`◦ • ◦ • →• ◦ ◦ • ◦ •`) and its Eq. (10) transition probabilities.

## Source correspondence

* `HydroPhys.tex` lines 75–78: `isRightPointer`, `isLeftPointer`, `isPlainParticle`,
  `isPlainHole`, `site_state_partition`.
* `HydroPhys.tex` lines 455–475, Eqs. (8)–(10): `nnLiftedMatrix`, `nnLiftedMatrix_eq_eight`,
  `nnLiftedMatrix_eq_nine`, `nnLiftedMatrix_eq_ten_right`, `nnLiftedMatrix_eq_ten_left`.
* `HydroPhys.tex` lines 476–485: `nnStepRight`, `nnStepLeft`, `nnStepRight_iterate`,
  `nnStepLeft_iterate`, `nnLiftedMatrix_nnStepRight_eq_one`, `nnLiftedMatrix_nnStepLeft_eq_one`.
* `HydroPhys.tex` lines 488–490: `nnLiftedMatrix_isStochasticMatrix`,
  `nnLiftedMatrix_mem_doublyStochastic_half`, `uniform_isStationaryMeasure_nnLifted_half`,
  `isStationaryMeasure_weightedNNLifted`, `uniform_isStationaryMeasure_nnLifted_iff`.
* `HydroPhys.tex` Fig. 2(c) (`TSARW_mapping_a_b.png`): `fig2cInitConfig` ($L = 10, N = 5$).

## Formalization Notes

* `HydroPhys.tex` lines 488–490 states that on a periodic lattice of length $L$, the
  nearest-neighbor lifted TASEP converges for all $\alpha$ to the stationary state with equal
  weights for all configurations. Because Eqs. (8)–(9) advance the pointer deterministically
  across clusters while Eq. (10) assigns probability $\alpha$ to left-pointing outcomes and
  $1 - \alpha$ to right-pointing outcomes from both `→• ◦` and `• ←◦`, the stationary weight
  ratio between right-pointing and left-pointing configurations is $(1 - \alpha) : \alpha$
  (`isStationaryMeasure_weightedNNLifted`). For every $0 < N < L$, the uniform distribution is
  stationary (and `nnLiftedMatrix L N α` is doubly stochastic) if and only if $\alpha = 1/2$
  (`uniform_isStationaryMeasure_nnLifted_iff`, `nnLiftedMatrix_mem_doublyStochastic_iff`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_10575

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Configuration Space, Site States, and Uniform Measure -/

section Config

/-- A nearest-neighbor lifted TASEP configuration $c = (\eta, p)$ on $\mathbb{Z}/L\mathbb{Z}$
with $N$ particles: an occupation map $\eta : \mathbb{Z}/L\mathbb{Z} \to \mathrm{Bool}$ of
cardinality $N$ paired with a pointer site $p \in \mathbb{Z}/L\mathbb{Z}$. -/
abbrev NNLiftedConfig (L N : ℕ) [NeZero L] : Type :=
  { c : (ZMod L → Bool) × ZMod L // (univ.filter fun x ↦ c.1 x).card = N }

/-- Site $x$ holds a right-pointing particle ($\eta(x) = \mathrm{true}$ and $p = x$). -/
def isRightPointer {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) : Prop :=
  c.1.1 x = true ∧ c.1.2 = x

lemma isRightPointer_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isRightPointer c x = (c.1.1 x = true ∧ c.1.2 = x) := by rfl

@[simp] lemma isRightPointer_iff {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isRightPointer c x ↔ c.1.1 x = true ∧ c.1.2 = x := by exact Iff.rfl

/-- Site $x$ holds a left-pointing hole ($\eta(x) = \mathrm{false}$ and $p = x$). -/
def isLeftPointer {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) : Prop :=
  c.1.1 x = false ∧ c.1.2 = x

lemma isLeftPointer_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isLeftPointer c x = (c.1.1 x = false ∧ c.1.2 = x) := by rfl

@[simp] lemma isLeftPointer_iff {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isLeftPointer c x ↔ c.1.1 x = false ∧ c.1.2 = x := by exact Iff.rfl

/-- Site $x$ holds a particle without the pointer ($\eta(x) = \mathrm{true}$ and $p \ne x$). -/
def isPlainParticle {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) : Prop :=
  c.1.1 x = true ∧ c.1.2 ≠ x

lemma isPlainParticle_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isPlainParticle c x = (c.1.1 x = true ∧ c.1.2 ≠ x) := by rfl

@[simp] lemma isPlainParticle_iff {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isPlainParticle c x ↔ c.1.1 x = true ∧ c.1.2 ≠ x := by exact Iff.rfl

/-- Site $x$ holds an empty site without the pointer ($\eta(x) = \mathrm{false}$ and
$p \ne x$). -/
def isPlainHole {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) : Prop :=
  c.1.1 x = false ∧ c.1.2 ≠ x

lemma isPlainHole_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isPlainHole c x = (c.1.1 x = false ∧ c.1.2 ≠ x) := by rfl

@[simp] lemma isPlainHole_iff {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isPlainHole c x ↔ c.1.1 x = false ∧ c.1.2 ≠ x := by exact Iff.rfl

/-- Every site $x$ in a configuration belongs to one of the four local states. -/
theorem site_state_partition {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x : ZMod L) :
    isRightPointer c x ∨ isLeftPointer c x ∨ isPlainParticle c x ∨ isPlainHole c x := by
  by_cases hη : c.1.1 x = true <;> by_cases hp : c.1.2 = x
  · exact Or.inl ⟨hη, hp⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hη, hp⟩))
  · exact Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hη, hp⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨Bool.eq_false_iff.mpr hη, hp⟩))

private def nnLiftedConfigEquiv (L N : ℕ) [NeZero L] :
    NNLiftedConfig L N ≃ powersetCard N (univ : Finset (ZMod L)) × ZMod L where
  toFun c := ⟨⟨univ.filter fun x ↦ c.1.1 x, mem_powersetCard.mpr ⟨subset_univ _, c.2⟩⟩, c.1.2⟩
  invFun q :=
    ⟨(fun x ↦ decide (x ∈ q.1.1), q.2), by
      have hf : (univ.filter fun x : ZMod L ↦ decide (x ∈ q.1.1)) = q.1.1 := by ext x; simp
      rw [hf]; exact (mem_powersetCard.mp q.1.2).2⟩
  left_inv c := by
    apply Subtype.ext; apply Prod.ext
    · ext x; simp
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext; ext x; simp
    · rfl

/-- Total number of nearest-neighbor lifted configurations on $L$ sites with $N$ particles is
$L \binom{L}{N}$. -/
theorem card_nnLiftedConfig (L N : ℕ) [NeZero L] :
    Fintype.card (NNLiftedConfig L N) = L * Nat.choose L N := by
  rw [Fintype.card_congr (nnLiftedConfigEquiv L N), Fintype.card_prod, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, ZMod.card L, Nat.mul_comm]

/-- Whenever $N \le L$, there exists at least one configuration in `NNLiftedConfig L N`. -/
theorem nonempty_nnLiftedConfig {L N : ℕ} [NeZero L] (hN : N ≤ L) :
    Nonempty (NNLiftedConfig L N) := by
  refine Fintype.card_pos_iff.mp ?_
  rw [card_nnLiftedConfig]
  exact Nat.mul_pos (NeZero.pos L) (Nat.choose_pos hN)

/-- The uniform probability weight $1 / |\mathrm{NNLiftedConfig}\ L\ N|$ on configurations. -/
noncomputable def uniformNNLifted (L N : ℕ) [NeZero L] : NNLiftedConfig L N → ℝ :=
  fun _ ↦ 1 / (Fintype.card (NNLiftedConfig L N) : ℝ)

lemma uniformNNLifted_def (L N : ℕ) [NeZero L] :
    uniformNNLifted L N = fun _ ↦ 1 / (Fintype.card (NNLiftedConfig L N) : ℝ) := by rfl

@[simp] lemma uniformNNLifted_apply (L N : ℕ) [NeZero L] (c : NNLiftedConfig L N) :
    uniformNNLifted L N c = 1 / (Fintype.card (NNLiftedConfig L N) : ℝ) := by rfl

/-- Explicit closed form `1 / (L * Nat.choose L N)` for `uniformNNLifted`. -/
theorem uniformNNLifted_eq_one_div_mul_choose (L N : ℕ) [NeZero L] (c : NNLiftedConfig L N) :
    uniformNNLifted L N c = 1 / ((L * Nat.choose L N : ℕ) : ℝ) := by
  rw [uniformNNLifted_apply, card_nnLiftedConfig]

/-- For $N \le L$, `uniformNNLifted L N` is a finite probability distribution. -/
theorem isProbDist_uniformNNLifted {L N : ℕ} [NeZero L] (hN : N ≤ L) :
    IsProbDist (uniformNNLifted L N) := by
  have hne : Nonempty (NNLiftedConfig L N) := nonempty_nnLiftedConfig hN
  have hpos : (0 : ℝ) < Fintype.card (NNLiftedConfig L N) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ div_nonneg zero_le_one hpos.le, ?_⟩
  simp only [uniformNNLifted_apply, sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  exact div_self hpos.ne'

end Config

/-! ### 2. Local Configuration Moves and Transition Matrix (Eqs. (8)–(10)) -/

section Transitions

/-- Move the pointer of `c` to site `q` without changing the particle occupations. -/
def nnMovePointer {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (q : ZMod L) :
    NNLiftedConfig L N :=
  ⟨(c.1.1, q), c.2⟩

lemma nnMovePointer_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (q : ZMod L) :
    nnMovePointer c q = ⟨(c.1.1, q), c.2⟩ := by rfl

@[simp] lemma nnMovePointer_fst {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (q : ZMod L) :
    (nnMovePointer c q).1.1 = c.1.1 := by rfl

@[simp] lemma nnMovePointer_snd {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (q : ZMod L) :
    (nnMovePointer c q).1.2 = q := by rfl

/-- Exchange occupations at sites `x` and `y` in `c` and place the pointer at `q`. -/
def nnSwapSites {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x y q : ZMod L) :
    NNLiftedConfig L N :=
  ⟨(c.1.1 ∘ Equiv.swap x y, q), by
    have hcard : (univ.filter fun z ↦ c.1.1 (Equiv.swap x y z)).card =
        (univ.filter fun z ↦ c.1.1 z).card :=
      Finset.card_bij (fun z _ ↦ Equiv.swap x y z)
        (fun z hz ↦ by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz)
        (fun _ _ _ _ h ↦ (Equiv.swap x y).injective h)
        (fun z hz ↦ ⟨Equiv.swap x y z, by
          simp only [mem_filter, mem_univ, true_and, Equiv.swap_apply_self] at hz ⊢; exact hz,
          Equiv.swap_apply_self x y z⟩)
    exact hcard.trans c.2⟩

@[simp] lemma nnSwapSites_fst {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x y q : ZMod L) :
    (nnSwapSites c x y q).1.1 = c.1.1 ∘ Equiv.swap x y := by rfl

@[simp] lemma nnSwapSites_snd {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (x y q : ZMod L) :
    (nnSwapSites c x y q).1.2 = q := by rfl

/-- One-step transition matrix of the nearest-neighbor lifted TASEP (Eqs. (8)–(10)) with pullback
parameter `α`. -/
noncomputable def nnLiftedMatrix (L N : ℕ) [NeZero L] (α : ℝ) :
    Matrix (NNLiftedConfig L N) (NNLiftedConfig L N) ℝ :=
  fun c c' ↦
    if c.1.1 c.1.2 = true then
      if c.1.1 (c.1.2 + 1) = true then
        if c' = nnMovePointer c (c.1.2 + 1) then 1 else 0
      else
        (if c' = nnSwapSites c c.1.2 (c.1.2 + 1) c.1.2 then α else 0) +
          (if c' = nnSwapSites c c.1.2 (c.1.2 + 1) (c.1.2 + 1) then 1 - α else 0)
    else
      if c.1.1 (c.1.2 - 1) = false then
        if c' = nnMovePointer c (c.1.2 - 1) then 1 else 0
      else
        (if c' = nnSwapSites c (c.1.2 - 1) c.1.2 (c.1.2 - 1) then α else 0) +
          (if c' = nnSwapSites c (c.1.2 - 1) c.1.2 c.1.2 then 1 - α else 0)

lemma nnLiftedMatrix_def (L N : ℕ) [NeZero L] (α : ℝ) :
    nnLiftedMatrix L N α = fun c c' ↦
      if c.1.1 c.1.2 = true then
        if c.1.1 (c.1.2 + 1) = true then
          if c' = nnMovePointer c (c.1.2 + 1) then 1 else 0
        else
          (if c' = nnSwapSites c c.1.2 (c.1.2 + 1) c.1.2 then α else 0) +
            (if c' = nnSwapSites c c.1.2 (c.1.2 + 1) (c.1.2 + 1) then 1 - α else 0)
      else
        if c.1.1 (c.1.2 - 1) = false then
          if c' = nnMovePointer c (c.1.2 - 1) then 1 else 0
        else
          (if c' = nnSwapSites c (c.1.2 - 1) c.1.2 (c.1.2 - 1) then α else 0) +
            (if c' = nnSwapSites c (c.1.2 - 1) c.1.2 c.1.2 then 1 - α else 0) := by rfl

/-- Eq. (8): a right-pointing particle adjacent to a particle passes the pointer rightward with
probability `1`. -/
theorem nnLiftedMatrix_eq_eight {L N : ℕ} [NeZero L] (α : ℝ) {c : NNLiftedConfig L N}
    (hp : c.1.1 c.1.2 = true) (hp1 : c.1.1 (c.1.2 + 1) = true) :
    nnLiftedMatrix L N α c (nnMovePointer c (c.1.2 + 1)) = 1 := by
  simp [nnLiftedMatrix_def, hp, hp1]

/-- Eq. (9): a left-pointing hole adjacent to a left hole passes the pointer leftward with
probability `1`. -/
theorem nnLiftedMatrix_eq_nine {L N : ℕ} [NeZero L] (α : ℝ) {c : NNLiftedConfig L N}
    (hp : c.1.1 c.1.2 = false) (hm1 : c.1.1 (c.1.2 - 1) = false) :
    nnLiftedMatrix L N α c (nnMovePointer c (c.1.2 - 1)) = 1 := by
  simp [nnLiftedMatrix_def, hp, hm1]

private lemma one_ne_zero_zmod {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at hv; omega

/-- Eq. (10), right-pointing particle facing a hole: swaps positions with pullback probability `α`
and forward probability `1 - α`. -/
theorem nnLiftedMatrix_eq_ten_right {L N : ℕ} [NeZero L] (hL : 2 ≤ L) (α : ℝ)
    {c : NNLiftedConfig L N} (hp : c.1.1 c.1.2 = true) (hp1 : c.1.1 (c.1.2 + 1) = false) :
    nnLiftedMatrix L N α c (nnSwapSites c c.1.2 (c.1.2 + 1) c.1.2) = α ∧
      nnLiftedMatrix L N α c (nnSwapSites c c.1.2 (c.1.2 + 1) (c.1.2 + 1)) = 1 - α := by
  have hne : c.1.2 + 1 ≠ c.1.2 := fun h ↦
    one_ne_zero_zmod hL (add_left_cancel (h.trans (add_zero _).symm))
  have hdiff : nnSwapSites c c.1.2 (c.1.2 + 1) c.1.2 ≠
      nnSwapSites c c.1.2 (c.1.2 + 1) (c.1.2 + 1) := fun h ↦
    hne (congrArg (fun d : NNLiftedConfig L N ↦ d.1.2) h).symm
  simp [nnLiftedMatrix_def, hp, hp1, hdiff, Ne.symm hdiff]

/-- Eq. (10), left-pointing hole facing a left particle: swaps positions with pullback probability
`α` and forward probability `1 - α`. -/
theorem nnLiftedMatrix_eq_ten_left {L N : ℕ} [NeZero L] (hL : 2 ≤ L) (α : ℝ)
    {c : NNLiftedConfig L N} (hp : c.1.1 c.1.2 = false) (hm1 : c.1.1 (c.1.2 - 1) = true) :
    nnLiftedMatrix L N α c (nnSwapSites c (c.1.2 - 1) c.1.2 (c.1.2 - 1)) = α ∧
      nnLiftedMatrix L N α c (nnSwapSites c (c.1.2 - 1) c.1.2 c.1.2) = 1 - α := by
  have hne : c.1.2 - 1 ≠ c.1.2 := fun h ↦ one_ne_zero_zmod hL (sub_eq_self.mp h)
  have hdiff : nnSwapSites c (c.1.2 - 1) c.1.2 (c.1.2 - 1) ≠
      nnSwapSites c (c.1.2 - 1) c.1.2 c.1.2 := fun h ↦
    hne (congrArg (fun d : NNLiftedConfig L N ↦ d.1.2) h)
  simp [nnLiftedMatrix_def, hp, hm1, hdiff, Ne.symm hdiff]

/-- Every entry of `nnLiftedMatrix L N α` is nonnegative when `0 ≤ α ≤ 1`. -/
theorem nnLiftedMatrix_nonneg {L N : ℕ} [NeZero L] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c c' : NNLiftedConfig L N) : 0 ≤ nnLiftedMatrix L N α c c' := by
  rw [nnLiftedMatrix_def]; dsimp only; split_ifs <;> linarith

/-- Every row of `nnLiftedMatrix L N α` sums to `1`. -/
theorem nnLiftedMatrix_row_sum (L N : ℕ) [NeZero L] (α : ℝ) (c : NNLiftedConfig L N) :
    ∑ c' : NNLiftedConfig L N, nnLiftedMatrix L N α c c' = 1 := by
  rw [nnLiftedMatrix_def]; dsimp only
  by_cases hp : c.1.1 c.1.2 = true
  · by_cases hp1 : c.1.1 (c.1.2 + 1) = true <;> simp [hp, hp1, sum_add_distrib]
  · by_cases hm1 : c.1.1 (c.1.2 - 1) = false <;> simp [hp, hm1, sum_add_distrib]

/-- For `0 ≤ α ≤ 1`, `nnLiftedMatrix L N α` is a row-stochastic matrix. -/
theorem nnLiftedMatrix_isStochasticMatrix {L N : ℕ} [NeZero L] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : IsStochasticMatrix (nnLiftedMatrix L N α) :=
  ⟨nnLiftedMatrix_nonneg hα0 hα1, nnLiftedMatrix_row_sum L N α⟩

end Transitions

/-! ### 3. Predecessor Analysis, Stationarity, and Doubly-Stochastic Regimes -/

section Stationarity

private lemma nnMovePointer_ext {L N : ℕ} [NeZero L] {c : NNLiftedConfig L N} {q : ZMod L}
    (h : q = c.1.2) : nnMovePointer c q = c := by
  apply Subtype.ext; apply Prod.ext <;> simp [nnMovePointer_fst, nnMovePointer_snd, h]

private lemma nnSwapSites_invol {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N)
    (x y p q : ZMod L) : nnSwapSites (nnSwapSites c x y p) x y q = nnMovePointer c q := by
  apply Subtype.ext; apply Prod.ext
  · ext z; simp [nnSwapSites_fst]
  · simp [nnSwapSites_snd, nnMovePointer_snd]

private lemma pred_move_iff {L N : ℕ} [NeZero L] (b : Bool) (d : ZMod L)
    (c c' : NNLiftedConfig L N) :
    (c.1.1 c.1.2 = b ∧ c.1.1 (c.1.2 + d) = b ∧ c' = nnMovePointer c (c.1.2 + d)) ↔
      (c'.1.1 c'.1.2 = b ∧ c'.1.1 (c'.1.2 - d) = b ∧ c = nnMovePointer c' (c'.1.2 - d)) := by
  constructor <;> rintro ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩
  · simpa [nnMovePointer_fst, nnMovePointer_snd] using h2
  · simpa [nnMovePointer_fst, nnMovePointer_snd, add_sub_cancel_right] using h1
  · exact (nnMovePointer_ext (by simp [nnMovePointer_snd])).symm
  · simpa [nnMovePointer_fst, nnMovePointer_snd] using h2
  · simpa [nnMovePointer_fst, nnMovePointer_snd, sub_add_cancel] using h1
  · exact (nnMovePointer_ext (by simp [nnMovePointer_snd])).symm

private lemma pred_swap_right_stay_iff {L N : ℕ} [NeZero L] (c c' : NNLiftedConfig L N) :
    (c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = false ∧
        c' = nnSwapSites c c.1.2 (c.1.2 + 1) c.1.2) ↔
      (c'.1.1 c'.1.2 = false ∧ c'.1.1 (c'.1.2 + 1) = true ∧
        c = nnSwapSites c' c'.1.2 (c'.1.2 + 1) c'.1.2) := by
  constructor <;> rintro ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [nnSwapSites_fst, nnSwapSites_snd, h1, h2, nnSwapSites_invol, nnMovePointer_ext]

private lemma pred_swap_right_step_iff {L N : ℕ} [NeZero L] (c c' : NNLiftedConfig L N) :
    (c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = false ∧
        c' = nnSwapSites c c.1.2 (c.1.2 + 1) (c.1.2 + 1)) ↔
      (c'.1.1 c'.1.2 = true ∧ c'.1.1 (c'.1.2 - 1) = false ∧
        c = nnSwapSites c' (c'.1.2 - 1) c'.1.2 (c'.1.2 - 1)) := by
  constructor <;> rintro ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [nnSwapSites_fst, nnSwapSites_snd, h1, h2, add_sub_cancel_right, sub_add_cancel,
      nnSwapSites_invol, nnMovePointer_ext]

private lemma pred_swap_left_step_iff {L N : ℕ} [NeZero L] (c c' : NNLiftedConfig L N) :
    (c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = true ∧
        c' = nnSwapSites c (c.1.2 - 1) c.1.2 (c.1.2 - 1)) ↔
      (c'.1.1 c'.1.2 = false ∧ c'.1.1 (c'.1.2 + 1) = true ∧
        c = nnSwapSites c' c'.1.2 (c'.1.2 + 1) (c'.1.2 + 1)) := by
  constructor <;> rintro ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [nnSwapSites_fst, nnSwapSites_snd, h1, h2, add_sub_cancel_right, sub_add_cancel,
      nnSwapSites_invol, nnMovePointer_ext]

private lemma pred_swap_left_stay_iff {L N : ℕ} [NeZero L] (c c' : NNLiftedConfig L N) :
    (c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = true ∧
        c' = nnSwapSites c (c.1.2 - 1) c.1.2 c.1.2) ↔
      (c'.1.1 c'.1.2 = true ∧ c'.1.1 (c'.1.2 - 1) = false ∧
        c = nnSwapSites c' (c'.1.2 - 1) c'.1.2 c'.1.2) := by
  constructor <;> rintro ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [nnSwapSites_fst, nnSwapSites_snd, h1, h2, nnSwapSites_invol, nnMovePointer_ext]

private lemma nnLiftedMatrix_entry_expand {L N : ℕ} [NeZero L] (α : ℝ)
    (c c' : NNLiftedConfig L N) :
    nnLiftedMatrix L N α c c' =
      (if c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = true ∧
          c' = nnMovePointer c (c.1.2 + 1) then 1 else 0) +
      (if c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = false ∧
          c' = nnSwapSites c c.1.2 (c.1.2 + 1) c.1.2 then α else 0) +
      (if c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = false ∧
          c' = nnSwapSites c c.1.2 (c.1.2 + 1) (c.1.2 + 1) then 1 - α else 0) +
      (if c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = false ∧
          c' = nnMovePointer c (c.1.2 - 1) then 1 else 0) +
      (if c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = true ∧
          c' = nnSwapSites c (c.1.2 - 1) c.1.2 (c.1.2 - 1) then α else 0) +
      (if c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = true ∧
          c' = nnSwapSites c (c.1.2 - 1) c.1.2 c.1.2 then 1 - α else 0) := by
  rw [nnLiftedMatrix_def]
  cases hc : c.1.1 c.1.2 <;> cases hcp : c.1.1 (c.1.2 + 1) <;> cases hcm : c.1.1 (c.1.2 - 1) <;>
    simp [hc, hcp, hcm]

private lemma sum_ite_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Prop) [Decidable P]
    (a : ι) (f : ι → ℝ) :
    (∑ x : ι, if P ∧ x = a then f x else 0) = if P then f a else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma sum_mul_nnLiftedMatrix {L N : ℕ} [NeZero L] (α : ℝ)
    (w : NNLiftedConfig L N → ℝ) (c' : NNLiftedConfig L N) :
    ∑ c : NNLiftedConfig L N, w c * nnLiftedMatrix L N α c c' =
      if c'.1.1 c'.1.2 = true then
        if c'.1.1 (c'.1.2 - 1) = true then
          w (nnMovePointer c' (c'.1.2 - 1))
        else
          (1 - α) * w (nnSwapSites c' (c'.1.2 - 1) c'.1.2 (c'.1.2 - 1)) +
            (1 - α) * w (nnSwapSites c' (c'.1.2 - 1) c'.1.2 c'.1.2)
      else
        if c'.1.1 (c'.1.2 + 1) = false then
          w (nnMovePointer c' (c'.1.2 + 1))
        else
          α * w (nnSwapSites c' c'.1.2 (c'.1.2 + 1) c'.1.2) +
            α * w (nnSwapSites c' c'.1.2 (c'.1.2 + 1) (c'.1.2 + 1)) := by
  have hterm (c : NNLiftedConfig L N) :
      w c * nnLiftedMatrix L N α c c' =
        (if (c'.1.1 c'.1.2 = true ∧ c'.1.1 (c'.1.2 - 1) = true) ∧
            c = nnMovePointer c' (c'.1.2 - 1) then w c else 0) +
        (if (c'.1.1 c'.1.2 = false ∧ c'.1.1 (c'.1.2 + 1) = true) ∧
            c = nnSwapSites c' c'.1.2 (c'.1.2 + 1) c'.1.2 then w c * α else 0) +
        (if (c'.1.1 c'.1.2 = true ∧ c'.1.1 (c'.1.2 - 1) = false) ∧
            c = nnSwapSites c' (c'.1.2 - 1) c'.1.2 (c'.1.2 - 1) then w c * (1 - α) else 0) +
        (if (c'.1.1 c'.1.2 = false ∧ c'.1.1 (c'.1.2 + 1) = false) ∧
            c = nnMovePointer c' (c'.1.2 + 1) then w c else 0) +
        (if (c'.1.1 c'.1.2 = false ∧ c'.1.1 (c'.1.2 + 1) = true) ∧
            c = nnSwapSites c' c'.1.2 (c'.1.2 + 1) (c'.1.2 + 1) then w c * α else 0) +
        (if (c'.1.1 c'.1.2 = true ∧ c'.1.1 (c'.1.2 - 1) = false) ∧
            c = nnSwapSites c' (c'.1.2 - 1) c'.1.2 c'.1.2 then w c * (1 - α) else 0) := by
    have hm2 := pred_move_iff false (-1) c c'
    simp only [← sub_eq_add_neg, sub_neg_eq_add] at hm2
    rw [nnLiftedMatrix_entry_expand]
    simp only [pred_move_iff true 1 c c', hm2, pred_swap_right_stay_iff,
      pred_swap_right_step_iff, pred_swap_left_step_iff, pred_swap_left_stay_iff, and_assoc,
      mul_add, mul_ite, mul_one, mul_zero]
  simp_rw [hterm, sum_add_distrib, sum_ite_and_eq]
  cases hp : c'.1.1 c'.1.2 <;> cases hm : c'.1.1 (c'.1.2 - 1) <;>
    cases hp1 : c'.1.1 (c'.1.2 + 1) <;> simp <;> ring

private lemma sum_col_nnLiftedMatrix {L N : ℕ} [NeZero L] (α : ℝ) (c' : NNLiftedConfig L N) :
    ∑ c : NNLiftedConfig L N, nnLiftedMatrix L N α c c' =
      if c'.1.1 c'.1.2 = true then
        if c'.1.1 (c'.1.2 - 1) = true then 1 else 2 * (1 - α)
      else
        if c'.1.1 (c'.1.2 + 1) = false then 1 else 2 * α := by
  have h := sum_mul_nnLiftedMatrix α (fun _ ↦ (1 : ℝ)) c'
  simp only [one_mul] at h
  rw [h]; split_ifs <;> ring

/-- Every column of `nnLiftedMatrix L N (1 / 2)` sums to `1`. -/
theorem nnLiftedMatrix_col_sum_half {L N : ℕ} [NeZero L] (c' : NNLiftedConfig L N) :
    ∑ c : NNLiftedConfig L N, nnLiftedMatrix L N (1 / 2) c c' = 1 := by
  rw [sum_col_nnLiftedMatrix]; split_ifs <;> norm_num

/-- At `α = 1 / 2`, `nnLiftedMatrix L N (1 / 2)` is doubly stochastic. -/
theorem nnLiftedMatrix_mem_doublyStochastic_half (L N : ℕ) [NeZero L] :
    nnLiftedMatrix L N (1 / 2) ∈ doublyStochastic ℝ (NNLiftedConfig L N) :=
  mem_doublyStochastic_iff_sum.mpr
    ⟨nnLiftedMatrix_nonneg (by norm_num) (by norm_num),
      nnLiftedMatrix_row_sum L N (1 / 2), nnLiftedMatrix_col_sum_half⟩

/-- At `α = 1 / 2`, the uniform distribution on all `L * Nat.choose L N` configurations is
stationary for `nnLiftedMatrix L N (1 / 2)`. -/
theorem uniform_isStationaryMeasure_nnLifted_half (L N : ℕ) [NeZero L] :
    IsStationaryMeasure (nnLiftedMatrix L N (1 / 2)) (uniformNNLifted L N) := by
  ext c'; simp only [Matrix.vecMul, dotProduct, uniformNNLifted_apply]
  rw [← mul_sum, nnLiftedMatrix_col_sum_half c', mul_one]

/-- When `N = 0` or `N = L`, `nnLiftedMatrix L N α` is doubly stochastic and preserves
`uniformNNLifted L N` for every `0 ≤ α ≤ 1`. -/
theorem nnLiftedMatrix_mem_doublyStochastic_of_degenerate {L N : ℕ} [NeZero L]
    (hN : N = 0 ∨ N = L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nnLiftedMatrix L N α ∈ doublyStochastic ℝ (NNLiftedConfig L N) := by
  refine mem_doublyStochastic_iff_sum.mpr
    ⟨nnLiftedMatrix_nonneg hα0 hα1, nnLiftedMatrix_row_sum L N α, fun c' ↦ ?_⟩
  rw [sum_col_nnLiftedMatrix]
  rcases hN with rfl | rfl
  · have hfalse (x : ZMod L) : c'.1.1 x = false := by
      by_contra hx
      have hpos : 0 < (univ.filter fun y ↦ c'.1.1 y).card :=
        Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, Bool.eq_true_of_not_eq_false hx⟩⟩
      omega
    simp [hfalse]
  · have htrue (x : ZMod N) : c'.1.1 x = true := by
      by_contra hx
      have hlt : (univ.filter fun y ↦ c'.1.1 y).card < (univ : Finset (ZMod N)).card :=
        Finset.card_lt_card ⟨subset_univ _, fun hsub ↦ hx (mem_filter.mp (hsub (mem_univ x))).2⟩
      rw [Finset.card_univ, ZMod.card N] at hlt; omega
    simp [htrue]

/-- Exact pointer-direction-weighted stationary distribution for interior densities `0 < N < L`
and general `α ∈ [0, 1]`: right-pointing configurations receive weight proportional to `1 - α`
and left-pointing configurations receive weight proportional to `α`. -/
noncomputable def weightedNNLifted (L N : ℕ) [NeZero L] (α : ℝ)
    (c : NNLiftedConfig L N) : ℝ :=
  (if c.1.1 c.1.2 = true then 1 - α else α) /
    (((1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ)) * (Nat.choose L N : ℝ))

lemma weightedNNLifted_def (L N : ℕ) [NeZero L] (α : ℝ) :
    weightedNNLifted L N α = fun c ↦
      (if c.1.1 c.1.2 = true then 1 - α else α) /
        (((1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ)) * (Nat.choose L N : ℝ)) := by rfl

@[simp] lemma weightedNNLifted_apply (L N : ℕ) [NeZero L] (α : ℝ) (c : NNLiftedConfig L N) :
    weightedNNLifted L N α c =
      (if c.1.1 c.1.2 = true then 1 - α else α) /
        (((1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ)) * (Nat.choose L N : ℝ)) := by rfl

private lemma weighted_denom_pos {L N : ℕ} (hN0 : 0 < N) (hNL : N < L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < ((1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ)) * (Nat.choose L N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hLNpos : (0 : ℝ) < (L - N : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNL)
  have hlin : 0 < (1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ) := by
    by_cases h0 : α = 0
    · subst h0; simp [hNpos]
    · linarith [mul_nonneg (sub_nonneg.mpr hα1) hNpos.le,
        mul_pos (lt_of_le_of_ne hα0 (Ne.symm h0)) hLNpos]
  exact mul_pos hlin (Nat.cast_pos.mpr (Nat.choose_pos hNL.le))

private lemma sum_ite_occ {L N : ℕ} [NeZero L] (α : ℝ) (η : ZMod L → Bool)
    (hη : (univ.filter fun x ↦ η x).card = N) :
    (∑ p : ZMod L, if η p = true then 1 - α else α) =
      (1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ) := by
  let s := univ.filter fun x : ZMod L ↦ η x
  have hcompl : (univ \ s).card = L - N := by
    rw [Finset.card_sdiff_of_subset (subset_univ s), Finset.card_univ, ZMod.card L, hη]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p : ZMod L ↦ η p = true)]
  have hf1 : univ.filter (fun p : ZMod L ↦ η p = true) = s := rfl
  have hf2 : univ.filter (fun p : ZMod L ↦ ¬ η p = true) = univ \ s := by ext p; simp [s]
  rw [hf1, hf2,
    Finset.sum_congr rfl (fun p hp ↦
      ite_eq_left_iff.mpr fun hnp ↦ absurd (mem_filter.mp hp).2 hnp),
    Finset.sum_congr rfl (fun p hp ↦
      ite_eq_right_iff.mpr fun hmem ↦
        absurd (mem_filter.mpr ⟨mem_univ p, hmem⟩) (Finset.mem_sdiff.mp hp).2),
    Finset.sum_const, Finset.sum_const, hη, hcompl, nsmul_eq_mul, nsmul_eq_mul, mul_comm,
    mul_comm ((L - N : ℕ) : ℝ)]

private lemma sum_weighted_numer {L N : ℕ} [NeZero L] (α : ℝ) :
    (∑ c : NNLiftedConfig L N, if c.1.1 c.1.2 = true then 1 - α else α) =
      ((1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ)) * (Nat.choose L N : ℝ) := by
  let S := powersetCard N (univ : Finset (ZMod L))
  rw [Fintype.sum_equiv (nnLiftedConfigEquiv L N) _
      (fun q : S × ZMod L ↦ if q.2 ∈ q.1.1 then 1 - α else α)
      fun c ↦ by simp [nnLiftedConfigEquiv],
    Fintype.sum_prod_type]
  have hinner (s : S) :
      (∑ p : ZMod L, if p ∈ s.1 then 1 - α else α) =
        (1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ) := by
    have hfilt : (univ.filter fun x : ZMod L ↦ decide (x ∈ s.1)) = s.1 := by ext x; simp
    have hcard : (univ.filter fun x : ZMod L ↦ decide (x ∈ s.1)).card = N := by
      rw [hfilt]; exact (mem_powersetCard.mp s.2).2
    simpa using sum_ite_occ α (fun x : ZMod L ↦ decide (x ∈ s.1)) hcard
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, ZMod.card L, nsmul_eq_mul, mul_comm]

/-- For `0 < N < L` and `0 ≤ α ≤ 1`, `weightedNNLifted L N α` is a probability distribution. -/
theorem isProbDist_weightedNNLifted {L N : ℕ} [NeZero L] (hN0 : 0 < N) (hNL : N < L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbDist (weightedNNLifted L N α) := by
  have hden := weighted_denom_pos hN0 hNL hα0 hα1
  refine ⟨fun c ↦ div_nonneg (by split_ifs <;> linarith) hden.le, ?_⟩
  simp_rw [weightedNNLifted_apply, ← sum_div, sum_weighted_numer α]
  exact div_self hden.ne'

/-- For every interior particle count `0 < N < L` and `0 ≤ α ≤ 1`, the positional marginal of
`weightedNNLifted L N α` over pointer positions equals `1 / Nat.choose L N` uniformly in `η`. -/
theorem sum_weightedNNLifted_fiber_occ {L N : ℕ} [NeZero L] (hN0 : 0 < N) (hNL : N < L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η : ZMod L → Bool) (hη : (univ.filter fun x ↦ η x).card = N) :
    ∑ p : ZMod L, weightedNNLifted L N α ⟨(η, p), hη⟩ = 1 / (Nat.choose L N : ℝ) := by
  have hden := weighted_denom_pos hN0 hNL hα0 hα1
  have hlin : (1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hden; exact lt_irrefl 0 hden
  simp_rw [weightedNNLifted_apply, ← sum_div, sum_ite_occ α η hη]
  field_simp [hlin]

/-- For every `0 < N < L` and `0 ≤ α ≤ 1`, `weightedNNLifted L N α` is stationary for
`nnLiftedMatrix L N α`. -/
theorem isStationaryMeasure_weightedNNLifted {L N : ℕ} [NeZero L] (hN0 : 0 < N) (hNL : N < L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStationaryMeasure (nnLiftedMatrix L N α) (weightedNNLifted L N α) := by
  have hden : ((1 - α) * (N : ℝ) + α * ((L - N : ℕ) : ℝ)) * (Nat.choose L N : ℝ) ≠ 0 :=
    (weighted_denom_pos hN0 hNL hα0 hα1).ne'
  ext c'
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_mul_nnLiftedMatrix α (weightedNNLifted L N α) c', weightedNNLifted_apply]
  cases hp : c'.1.1 c'.1.2
  · cases hp1 : c'.1.1 (c'.1.2 + 1)
    · simp [hp, hp1, weightedNNLifted_apply, nnMovePointer_fst, nnMovePointer_snd]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, hp1, weightedNNLifted_apply,
        nnSwapSites_fst, nnSwapSites_snd, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      have hfalse : (true = false) ↔ False := by decide
      simp only [hfalse, ↓reduceIte]; field_simp [hden]; ring
  · cases hm1 : c'.1.1 (c'.1.2 - 1)
    · simp only [hp, ↓reduceIte, hm1, Bool.false_eq_true, weightedNNLifted_apply,
        nnSwapSites_fst, nnSwapSites_snd, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      field_simp [hden]; ring
    · simp [hp, hm1, weightedNNLifted_apply, nnMovePointer_fst, nnMovePointer_snd]

private noncomputable def stepInterfaceWitness {L N : ℕ} [NeZero L] (hN0 : 0 < N) (hNL : N < L) :
    { c₀ : NNLiftedConfig L N // c₀.1.1 c₀.1.2 = true ∧ c₀.1.1 (c₀.1.2 - 1) = false } := by
  classical
  let s : Finset (ZMod L) := (Finset.range N).image (fun k : ℕ ↦ (k : ZMod L))
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ZMod L)) (Finset.range N) := by
    intro a ha b hb hab
    have haL : a < L := (Finset.mem_range.mp ha).trans hNL
    have hbL : b < L := (Finset.mem_range.mp hb).trans hNL
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt haL, ZMod.val_natCast_of_lt hbL] at hval
  have hcard : s.card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hmem0 : (0 : ZMod L) ∈ s :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN0, Nat.cast_zero⟩
  have hnotm1 : (-1 : ZMod L) ∉ s := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
    have hk1 : ((k + 1 : ℕ) : ZMod L) = 0 := by push_cast; rw [hkeq, neg_add_cancel]
    have hdvd : L ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) L).mp hk1
    have hle : L ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
    have hkN : k < N := Finset.mem_range.mp hk
    omega
  refine ⟨⟨(fun x ↦ decide (x ∈ s), 0), by
    have hf : (univ.filter fun x : ZMod L ↦ decide (x ∈ s)) = s := by ext x; simp
    rw [hf, hcard]⟩, ?_, ?_⟩
  · simpa using hmem0
  · simpa using hnotm1

/-- For every interior particle count `0 < N < L`, `uniformNNLifted L N` is stationary for
`nnLiftedMatrix L N α` if and only if `α = 1 / 2`. -/
theorem uniform_isStationaryMeasure_nnLifted_iff {L N : ℕ} [NeZero L] (hN0 : 0 < N)
    (hNL : N < L) {α : ℝ} :
    IsStationaryMeasure (nnLiftedMatrix L N α) (uniformNNLifted L N) ↔ α = 1 / 2 := by
  constructor
  · intro hstat
    obtain ⟨c₀, hc₀1, hc₀m⟩ := stepInterfaceWitness hN0 hNL
    have h0 := congrFun hstat c₀
    simp only [Matrix.vecMul, dotProduct, uniformNNLifted_apply] at h0
    rw [← mul_sum, sum_col_nnLiftedMatrix, hc₀1, hc₀m] at h0
    have hcard : (Fintype.card (NNLiftedConfig L N) : ℝ) ≠ 0 := by
      have : Nonempty (NNLiftedConfig L N) := ⟨c₀⟩
      exact (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    have hmul := congrArg (fun t ↦ (Fintype.card (NNLiftedConfig L N) : ℝ) * t) h0
    field_simp [hcard] at hmul
    linarith
  · rintro rfl; exact uniform_isStationaryMeasure_nnLifted_half L N

/-- For every `0 < N < L` and `0 ≤ α ≤ 1`, `nnLiftedMatrix L N α` is doubly stochastic if and
only if `α = 1 / 2`. -/
theorem nnLiftedMatrix_mem_doublyStochastic_iff {L N : ℕ} [NeZero L] (hN0 : 0 < N) (hNL : N < L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nnLiftedMatrix L N α ∈ doublyStochastic ℝ (NNLiftedConfig L N) ↔ α = 1 / 2 := by
  constructor
  · intro hds
    obtain ⟨c₀, hc₀1, hc₀m⟩ := stepInterfaceWitness hN0 hNL
    have hcol := sum_col_of_mem_doublyStochastic hds c₀
    rw [sum_col_nnLiftedMatrix, hc₀1, hc₀m] at hcol
    simp only [Bool.false_eq_true, ↓reduceIte] at hcol
    linarith
  · rintro rfl; exact nnLiftedMatrix_mem_doublyStochastic_half L N

end Stationarity

/-! ### 4. Deterministic Cluster-Crossing Iterates (Lines 476–485) -/

section ClusterCrossing

/-- Deterministic single-step rightward pointer advance across adjacent particles (Eq. (8)). -/
def nnStepRight {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) : NNLiftedConfig L N :=
  if c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = true then nnMovePointer c (c.1.2 + 1) else c

lemma nnStepRight_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) :
    nnStepRight c =
      if c.1.1 c.1.2 = true ∧ c.1.1 (c.1.2 + 1) = true then
        nnMovePointer c (c.1.2 + 1)
      else c := by rfl

/-- Deterministic single-step leftward pointer advance across adjacent holes (Eq. (9)). -/
def nnStepLeft {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) : NNLiftedConfig L N :=
  if c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = false then nnMovePointer c (c.1.2 - 1) else c

lemma nnStepLeft_def {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) :
    nnStepLeft c =
      if c.1.1 c.1.2 = false ∧ c.1.1 (c.1.2 - 1) = false then
        nnMovePointer c (c.1.2 - 1)
      else c := by rfl

private lemma nnMovePointer_nnMovePointer {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N)
    (p q : ZMod L) : nnMovePointer (nnMovePointer c p) q = nnMovePointer c q := by
  apply Subtype.ext; apply Prod.ext <;> simp [nnMovePointer_fst, nnMovePointer_snd]

/-- Crossing a contiguous block of `r` particles right of the pointer in `r` deterministic
steps of Eq. (8). -/
theorem nnStepRight_iterate {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (r : ℕ)
    (hblock : ∀ k ≤ r, c.1.1 (c.1.2 + (k : ZMod L)) = true) :
    nnStepRight^[r] c = nnMovePointer c (c.1.2 + (r : ZMod L)) := by
  induction r with
  | zero => exact (nnMovePointer_ext (by simp)).symm
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih fun k hk ↦ hblock k (Nat.le_succ_of_le hk)]
    have h0 := hblock r (Nat.le_succ r)
    have h1 := hblock (r + 1) le_rfl
    push_cast at h1
    rw [nnStepRight_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by simpa using h0,
      by simpa [add_assoc] using h1⟩ hnot, nnMovePointer_nnMovePointer]
    congr 1; simp only [nnMovePointer_snd]; push_cast; ring

/-- Each step `k < r` along a contiguous particle block has transition probability `1` in
`nnLiftedMatrix L N α`. -/
theorem nnLiftedMatrix_nnStepRight_eq_one {L N : ℕ} [NeZero L] (α : ℝ)
    (c : NNLiftedConfig L N) {r k : ℕ} (hkr : k < r)
    (hblock : ∀ j ≤ r, c.1.1 (c.1.2 + (j : ZMod L)) = true) :
    nnLiftedMatrix L N α (nnStepRight^[k] c) (nnStepRight^[k + 1] c) = 1 := by
  rw [nnStepRight_iterate c k fun j hj ↦ hblock j (hj.trans hkr.le),
    nnStepRight_iterate c (k + 1) fun j hj ↦ hblock j (hj.trans hkr)]
  have h1 := hblock (k + 1) hkr; push_cast at h1
  have hnext : nnMovePointer c (c.1.2 + ((k + 1 : ℕ) : ZMod L)) =
      nnMovePointer (nnMovePointer c (c.1.2 + (k : ZMod L)))
        ((nnMovePointer c (c.1.2 + (k : ZMod L))).1.2 + 1) := by
    rw [nnMovePointer_nnMovePointer]; congr 1; push_cast; simp [add_assoc]
  rw [hnext]
  exact nnLiftedMatrix_eq_eight α (by simpa using hblock k hkr.le) (by simpa [add_assoc] using h1)

/-- Crossing a contiguous block of `g` holes left of the pointer in `g` deterministic steps of
Eq. (9), decomposing a lifted-TASEP pullback jump into local hole-crossing steps. -/
theorem nnStepLeft_iterate {L N : ℕ} [NeZero L] (c : NNLiftedConfig L N) (g : ℕ)
    (hblock : ∀ k ≤ g, c.1.1 (c.1.2 - (k : ZMod L)) = false) :
    nnStepLeft^[g] c = nnMovePointer c (c.1.2 - (g : ZMod L)) := by
  induction g with
  | zero => exact (nnMovePointer_ext (by simp)).symm
  | succ g ih =>
    rw [Function.iterate_succ_apply', ih fun k hk ↦ hblock k (Nat.le_succ_of_le hk)]
    have h0 := hblock g (Nat.le_succ g)
    have h1 := hblock (g + 1) le_rfl
    push_cast at h1
    rw [nnStepLeft_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by simpa using h0,
      by simpa [sub_sub] using h1⟩ hnot, nnMovePointer_nnMovePointer]
    congr 1; simp only [nnMovePointer_snd]; push_cast; ring

/-- Each step `k < g` along a contiguous hole block has transition probability `1` in
`nnLiftedMatrix L N α`. -/
theorem nnLiftedMatrix_nnStepLeft_eq_one {L N : ℕ} [NeZero L] (α : ℝ)
    (c : NNLiftedConfig L N) {g k : ℕ} (hkg : k < g)
    (hblock : ∀ j ≤ g, c.1.1 (c.1.2 - (j : ZMod L)) = false) :
    nnLiftedMatrix L N α (nnStepLeft^[k] c) (nnStepLeft^[k + 1] c) = 1 := by
  rw [nnStepLeft_iterate c k fun j hj ↦ hblock j (hj.trans hkg.le),
    nnStepLeft_iterate c (k + 1) fun j hj ↦ hblock j (hj.trans hkg)]
  have h1 := hblock (k + 1) hkg; push_cast at h1
  have hnext : nnMovePointer c (c.1.2 - ((k + 1 : ℕ) : ZMod L)) =
      nnMovePointer (nnMovePointer c (c.1.2 - (k : ZMod L)))
        ((nnMovePointer c (c.1.2 - (k : ZMod L))).1.2 - 1) := by
    rw [nnMovePointer_nnMovePointer]; congr 1; push_cast; simp [sub_sub]
  rw [hnext]
  exact nnLiftedMatrix_eq_nine α (by simpa using hblock k hkg.le) (by simpa [sub_sub] using h1)

end ClusterCrossing

/-! ### 5. Concrete Non-Degenerate Witness (Fig. 2(c), $L = 10, N = 5$) -/

section Witness

/-- Occupation pattern $\circ\ \bullet\ \circ\ \bullet\ \bullet\ \circ\ \circ\ \bullet\ \circ\
\bullet$ on $\mathbb{Z}/10\mathbb{Z}$ ($5$ particles at sites $1, 3, 4, 7, 9$) from $t = 0$ of
Fig. 2(c). -/
@[expose] def fig2cOccupation (x : ZMod 10) : Bool :=
  decide (x.val ∈ ({1, 3, 4, 7, 9} : Finset ℕ))

/-- Initial configuration $c_0$ at $t = 0$ of Fig. 2(c) on $L = 10, N = 5$ with pointer at site
$4$ ($\circ\ \bullet\ \circ\ \bullet\ \to\!\bullet\ \circ\ \circ\ \bullet\ \circ\ \bullet$). -/
@[expose] def fig2cInitConfig : NNLiftedConfig 10 5 :=
  ⟨(fig2cOccupation, 4), by decide⟩

/-- Nonemptiness witness for `NNLiftedConfig 10 5`. -/
theorem nonempty_nnLiftedConfig_ten_five : Nonempty (NNLiftedConfig 10 5) :=
  ⟨fig2cInitConfig⟩

/-- Local site states of `fig2cInitConfig` at sites `0`, `1`, `4`, `5`, and `6`. -/
theorem fig2c_site_states :
    isPlainHole fig2cInitConfig 0 ∧
      isPlainParticle fig2cInitConfig 1 ∧
      isRightPointer fig2cInitConfig 4 ∧
      isPlainHole fig2cInitConfig 5 ∧
      isPlainHole fig2cInitConfig 6 := by
  simp only [isPlainHole_iff, isPlainParticle_iff, isRightPointer_iff]
  decide

/-- Eq. (10) transition probabilities from `fig2cInitConfig` (`→• ◦` at sites `(4, 5)`):
pullback to `←◦ •` ($t = 1$ in Fig. 2(c)) has weight `α`, and forward move to `◦ →•` has weight
`1 - α`. -/
theorem fig2c_transitions (α : ℝ) :
    nnLiftedMatrix 10 5 α fig2cInitConfig (nnSwapSites fig2cInitConfig 4 5 4) = α ∧
      nnLiftedMatrix 10 5 α fig2cInitConfig (nnSwapSites fig2cInitConfig 4 5 5) = 1 - α := by
  have hp : fig2cInitConfig.1.1 fig2cInitConfig.1.2 = true := by decide
  have hp1 : fig2cInitConfig.1.1 (fig2cInitConfig.1.2 + 1) = false := by decide
  have hptr : fig2cInitConfig.1.2 = (4 : ZMod 10) := by decide
  have h5 : (4 : ZMod 10) + 1 = 5 := by decide
  simpa [hptr, h5] using nnLiftedMatrix_eq_ten_right (by decide : 2 ≤ 10) α hp hp1

end Witness

end Papers.arxiv_2503_10575
