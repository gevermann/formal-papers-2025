module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.MixingAssumptions

import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Bernstein Big-Block / Small-Block Decomposition and Numerator Second-Moment Bound

Formalizes Bernstein's big-block, small-block, and remainder-block partition of `Fin T`, the
decomposition of the centered Nadaraya–Watson empirical CDF numerator `nwZ`, canonical block-size
asymptotics, and the uniform `O(1 / (T h² φ(h)²) + h²)` second-moment bound under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2504.06453».bigBlockFinset`, `Papers.«arxiv-2504.06453».smallBlockFinset`,
  `Papers.«arxiv-2504.06453».remBlockFinset`,
  `Papers.«arxiv-2504.06453».sum_fin_eq_bigBlock_add_smallBlock_add_remBlock`: Bernstein block
  partition of `Fin T` with cardinality, disjointness, and lag-separation bounds.
* `Papers.«arxiv-2504.06453».bigBlockSum`, `Papers.«arxiv-2504.06453».smallBlockSum`,
  `Papers.«arxiv-2504.06453».remBlockSum`, `Papers.«arxiv-2504.06453».integral_nwZ_sq_le_three_mul`:
  normalized block sums `Λ_{t,T}`, `Π_{t,T}`, `Ξ_{t,T}` and Cauchy–Schwarz reduction.
* `Papers.«arxiv-2504.06453».bernsteinBigBlockSize`,
  `Papers.«arxiv-2504.06453».bernsteinSmallBlockSize`: canonical block-size sequences and rates.
* `Papers.«arxiv-2504.06453».eventually_integral_nwZ_sq_le`,
  `Papers.«arxiv-2504.06453».eventually_integral_nwZ_sq_le_of_additive`: uniform numerator
  second-moment bound and its additive-regression specialization.

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`), Appendix B,
Proposition 5 (`\label{prop: control of square of sums}`, L829–839) and Appendix C.3
(`\label{eqn: bernstein blocking}`, `\label{eqn: blocking asymptotics}`, L1060–1590).

## Formalization notes

In `wasslsfts.tex` (`arXiv:2504.06453v1`) L1064 and L1074–1079, `1 / (T h^{d+1})` is a Euclidean
holdover typo for `1 / (T h φ(h))`. In L1125, L1169–1170, L1325, and L1507, Proposition 3(iii)'s
signed bound is applied to `|1_{Y ≤ y} - F^\star_t(y|x)|`, and L1215, L1402, and L1572 drop one
factor of `∑ K_{h,1}` (kept in L1293 and L1481). Bounding `|nwZTerm| ≤ K_2(0)` for variances/`L^p`
norms and expanding `𝔼[B²] = Var[B] + (𝔼[B])²` via Proposition 3(iii) and Vogt's Riemann-sum bound
establishes the exact `O(1 / (T h² φ(h)²) + h²)` rate cleanly.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Bernstein Big-Block, Small-Block, and Remainder-Block Partition of `Fin T` -/

section BernsteinBlockPartition
/-- The `l`-th Bernstein big block `{a : Fin T | l * (r + s) ≤ a < l * (r + s) + r}`. -/
def bigBlockFinset (T r s l : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun a : Fin T ↦ l * (r + s) ≤ a.1 ∧ a.1 < l * (r + s) + r
theorem bigBlockFinset_def (T r s l : ℕ) : bigBlockFinset T r s l =
    Finset.univ.filter fun a : Fin T ↦ l * (r + s) ≤ a.1 ∧ a.1 < l * (r + s) + r := by rfl
@[simp, grind =] theorem mem_bigBlockFinset_iff {T r s l : ℕ} {a : Fin T} :
    a ∈ bigBlockFinset T r s l ↔ l * (r + s) ≤ a.1 ∧ a.1 < l * (r + s) + r := by
  simp [bigBlockFinset_def]
/-- The `l`-th Bernstein small block `{a : Fin T | l * (r + s) + r ≤ a < (l + 1) * (r + s)}`. -/
def smallBlockFinset (T r s l : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun a : Fin T ↦ l * (r + s) + r ≤ a.1 ∧ a.1 < (l + 1) * (r + s)
theorem smallBlockFinset_def (T r s l : ℕ) : smallBlockFinset T r s l =
    Finset.univ.filter fun a : Fin T ↦ l * (r + s) + r ≤ a.1 ∧ a.1 < (l + 1) * (r + s) := by rfl
@[simp, grind =] theorem mem_smallBlockFinset_iff {T r s l : ℕ} {a : Fin T} :
    a ∈ smallBlockFinset T r s l ↔ l * (r + s) + r ≤ a.1 ∧ a.1 < (l + 1) * (r + s) := by
  simp [smallBlockFinset_def]
/-- The trailing Bernstein remainder block `{a : Fin T | (T / (r + s)) * (r + s) ≤ a}`. -/
def remBlockFinset (T r s : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun a : Fin T ↦ (T / (r + s)) * (r + s) ≤ a.1
theorem remBlockFinset_def (T r s : ℕ) : remBlockFinset T r s =
    Finset.univ.filter fun a : Fin T ↦ (T / (r + s)) * (r + s) ≤ a.1 := by rfl
@[simp, grind =] theorem mem_remBlockFinset_iff {T r s : ℕ} {a : Fin T} :
    a ∈ remBlockFinset T r s ↔ (T / (r + s)) * (r + s) ≤ a.1 := by simp [remBlockFinset_def]
private lemma card_finset_le_of_interval {T : ℕ} (S : Finset (Fin T)) (base m : ℕ)
    (hS : ∀ a ∈ S, base ≤ a.1 ∧ a.1 < base + m) : S.card ≤ m := by
  let f : Fin T → ℕ := fun a ↦ a.1 - base
  have hm : Set.MapsTo f S (Finset.range m) := fun a ha ↦ by
    have := hS a ha; simp only [Finset.coe_range, Set.mem_Iio, f]; omega
  have hi : Set.InjOn f S := fun a ha b hb hab ↦ by
    have := hS a ha; have := hS b hb; apply Fin.ext; dsimp only [f] at hab; omega
  simpa using Finset.card_le_card_of_injOn f hm hi
/-- Every big block `bigBlockFinset T r s l` has cardinality at most `r`. -/
theorem card_bigBlockFinset_le (T r s l : ℕ) : (bigBlockFinset T r s l).card ≤ r :=
  card_finset_le_of_interval _ (l * (r + s)) r fun _ ha ↦ mem_bigBlockFinset_iff.mp ha
/-- Every small block `smallBlockFinset T r s l` has cardinality at most `s`. -/
theorem card_smallBlockFinset_le (T r s l : ℕ) : (smallBlockFinset T r s l).card ≤ s :=
  card_finset_le_of_interval _ (l * (r + s) + r) s fun _ ha ↦ by
    rcases mem_smallBlockFinset_iff.mp ha with ⟨h1, h2⟩; exact ⟨h1, h2.trans_eq (by ring)⟩
/-- Whenever `0 < r + s`, `remBlockFinset T r s` has cardinality at most `r + s`. -/
theorem card_remBlockFinset_le (T : ℕ) {r s : ℕ} (hrs : 0 < r + s) :
    (remBlockFinset T r s).card ≤ r + s :=
  card_finset_le_of_interval _ ((T / (r + s)) * (r + s)) (r + s) fun a ha ↦ by
    refine ⟨mem_remBlockFinset_iff.mp ha, a.2.trans_le ?_⟩
    have hdiv := Nat.div_add_mod T (r + s); have hmod := Nat.mod_lt T hrs
    rw [Nat.mul_comm] at hdiv; omega
private lemma mul_add_le_of_lt {l₁ l₂ : ℕ} (r s : ℕ) (h : l₁ < l₂) :
    l₁ * (r + s) + r + s ≤ l₂ * (r + s) :=
  (by ring : l₁ * (r + s) + r + s = (l₁ + 1) * (r + s)).le.trans (Nat.mul_le_mul_right _ h)
/-- Distinct big blocks (`l₁ ≠ l₂`) are separated by lag strictly exceeding `s`. -/
theorem lag_gt_small_of_mem_bigBlockFinset_ne {T r s l₁ l₂ : ℕ} (hl : l₁ ≠ l₂)
    {a b : Fin T} (ha : a ∈ bigBlockFinset T r s l₁) (hb : b ∈ bigBlockFinset T r s l₂) :
    s < Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  rcases mem_bigBlockFinset_iff.mp ha, mem_bigBlockFinset_iff.mp hb with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  rcases lt_or_gt_of_ne hl with h | h <;> (have := mul_add_le_of_lt r s h; omega)
/-- Distinct small blocks (`l₁ ≠ l₂`) are separated by lag strictly exceeding `r`. -/
theorem lag_gt_big_of_mem_smallBlockFinset_ne {T r s l₁ l₂ : ℕ} (hl : l₁ ≠ l₂)
    {a b : Fin T} (ha : a ∈ smallBlockFinset T r s l₁) (hb : b ∈ smallBlockFinset T r s l₂) :
    r < Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  rcases mem_smallBlockFinset_iff.mp ha with ⟨ha1, ha2⟩
  rcases mem_smallBlockFinset_iff.mp hb with ⟨hb1, hb2⟩
  have ha2' : a.1 < l₁ * (r + s) + r + s := ha2.trans_eq (by ring)
  have hb2' : b.1 < l₂ * (r + s) + r + s := hb2.trans_eq (by ring)
  rcases lt_or_gt_of_ne hl with h | h <;> (have := mul_add_le_of_lt r s h; omega)
/-- The family `bigBlockFinset T r s` is pairwise disjoint on every index set `S : Set ℕ`. -/
theorem pairwiseDisjoint_bigBlockFinset (T r s : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (bigBlockFinset T r s) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ ha1 ha2 ↦ by
    have hlag := lag_gt_small_of_mem_bigBlockFinset_ne hne ha1 ha2; simp at hlag
/-- The family `smallBlockFinset T r s` is pairwise disjoint on every index set `S : Set ℕ`. -/
theorem pairwiseDisjoint_smallBlockFinset (T r s : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (smallBlockFinset T r s) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ ha1 ha2 ↦ by
    have hlag := lag_gt_big_of_mem_smallBlockFinset_ne hne ha1 ha2; simp at hlag
/-- Every big block is disjoint from every small block. -/
theorem disjoint_bigBlockFinset_smallBlockFinset (T r s l₁ l₂ : ℕ) :
    Disjoint (bigBlockFinset T r s l₁) (smallBlockFinset T r s l₂) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦ by
    rcases mem_bigBlockFinset_iff.mp ha with ⟨ha1, ha2⟩
    rcases mem_smallBlockFinset_iff.mp hb with ⟨hb1, hb2⟩
    have hb2' : _ < l₂ * (r + s) + r + s := hb2.trans_eq (by ring)
    rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
    · have := mul_add_le_of_lt r s hlt; omega
    · omega
    · have := mul_add_le_of_lt r s hgt; omega
/-- Every big block with `l < T / (r + s)` is disjoint from `remBlockFinset T r s`. -/
theorem disjoint_bigBlockFinset_remBlockFinset {T r s l : ℕ} (hl : l < T / (r + s)) :
    Disjoint (bigBlockFinset T r s l) (remBlockFinset T r s) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦ by
    rcases mem_bigBlockFinset_iff.mp ha with ⟨_, ha2⟩
    have := mem_remBlockFinset_iff.mp hb; have := mul_add_le_of_lt r s hl; omega
/-- Every small block with `l < T / (r + s)` is disjoint from `remBlockFinset T r s`. -/
theorem disjoint_smallBlockFinset_remBlockFinset {T r s l : ℕ} (hl : l < T / (r + s)) :
    Disjoint (smallBlockFinset T r s l) (remBlockFinset T r s) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦
    not_lt_of_ge ((Nat.mul_le_mul_right (r + s) hl).trans (mem_remBlockFinset_iff.mp hb))
      (mem_smallBlockFinset_iff.mp ha).2

/-- Exact Bernstein block partition of any sum over `Fin T` when `0 < r + s`. -/
theorem sum_fin_eq_bigBlock_add_smallBlock_add_remBlock {T r s : ℕ} (hrs : 0 < r + s)
    (g : Fin T → ℝ) : ∑ a : Fin T, g a =
      (∑ l ∈ Finset.range (T / (r + s)), ∑ a ∈ bigBlockFinset T r s l, g a) +
      (∑ l ∈ Finset.range (T / (r + s)), ∑ a ∈ smallBlockFinset T r s l, g a) +
      ∑ a ∈ remBlockFinset T r s, g a := by
  set v : ℕ := T / (r + s)
  let U₁ := (Finset.range v).biUnion (bigBlockFinset T r s)
  let U₂ := (Finset.range v).biUnion (smallBlockFinset T r s)
  have h12 : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_biUnion.mp h1, Finset.mem_biUnion.mp h2 with ⟨⟨l₁, _, h1⟩, ⟨l₂, _, h2⟩⟩
    exact Finset.disjoint_left.mp (disjoint_bigBlockFinset_smallBlockFinset T r s l₁ l₂) h1 h2
  have h13 : Disjoint U₁ (remBlockFinset T r s) := Finset.disjoint_left.mpr fun _ h1 h3 ↦ by
    rcases Finset.mem_biUnion.mp h1 with ⟨l, hl, h1⟩
    exact Finset.disjoint_left.mp (disjoint_bigBlockFinset_remBlockFinset (Finset.mem_range.mp hl))
      h1 h3
  have h23 : Disjoint U₂ (remBlockFinset T r s) := Finset.disjoint_left.mpr fun _ h2 h3 ↦ by
    rcases Finset.mem_biUnion.mp h2 with ⟨l, hl, h2⟩
    exact Finset.disjoint_left.mp
      (disjoint_smallBlockFinset_remBlockFinset (Finset.mem_range.mp hl)) h2 h3
  have huniv : (Finset.univ : Finset (Fin T)) = (U₁ ∪ U₂) ∪ remBlockFinset T r s := by
    ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      mem_bigBlockFinset_iff, mem_smallBlockFinset_iff, mem_remBlockFinset_iff, true_iff, U₁, U₂]
    let l : ℕ := a.1 / (r + s); have hl_lo : l * (r + s) ≤ a.1 := Nat.div_mul_le_self a.1 (r + s)
    have hl_hi : a.1 < l * (r + s) + (r + s) := by
      have h1 := Nat.div_add_mod a.1 (r + s); have h2 := Nat.mod_lt a.1 hrs
      rw [Nat.mul_comm] at h1; dsimp only [l]; omega
    rcases lt_or_ge l v with hlv | hvl
    · rcases lt_or_ge a.1 (l * (r + s) + r) with hbig | hsmall
      · exact Or.inl (Or.inl ⟨l, hlv, hl_lo, hbig⟩)
      · exact Or.inl (Or.inr ⟨l, hlv, hsmall, hl_hi.trans_eq (by ring)⟩)
    · exact Or.inr ((Nat.mul_le_mul_right (r + s) hvl).trans hl_lo)
  rw [huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.sum_union h12,
    Finset.sum_biUnion (pairwiseDisjoint_bigBlockFinset T r s _),
    Finset.sum_biUnion (pairwiseDisjoint_smallBlockFinset T r s _)]

end BernsteinBlockPartition

/-! ### 2. Normalized Block Sums `Λ_{t,T}`, `Π_{t,T}`, `Ξ_{t,T}` and Exact Decomposition -/

section BernsteinBlockSums
variable {ℋ : Type*} [PseudoMetricSpace ℋ]

/-- Normalized `l`-th big-block term `Λ_{l,t,T}(y, x)`. -/
def bigBlockTerm (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s l : ℕ) (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) : ℝ := (1 / ((T : ℝ) * h * φh)) * ∑ a ∈ bigBlockFinset T r s l,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F
@[simp, grind =] theorem bigBlockTerm_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s l : ℕ)
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) :
    bigBlockTerm K₁ K₂ h φh r s l X Y u x y F = (1 / ((T : ℝ) * h * φh)) *
      ∑ a ∈ bigBlockFinset T r s l,
        scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F := by rfl
/-- Total normalized big-block sum `Λ_{t,T}(y, x) = ∑_{l < T / (r + s)} Λ_{l,t,T}(y, x)`. -/
def bigBlockSum (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s : ℕ) (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (T / (r + s)), bigBlockTerm K₁ K₂ h φh r s l X Y u x y F
@[simp, grind =] theorem bigBlockSum_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s : ℕ)
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) :
    bigBlockSum K₁ K₂ h φh r s X Y u x y F =
      ∑ l ∈ Finset.range (T / (r + s)), bigBlockTerm K₁ K₂ h φh r s l X Y u x y F := by rfl
/-- Normalized `l`-th small-block term `Π_{l,t,T}(y, x)`. -/
def smallBlockTerm (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s l : ℕ) (X : Fin T → ℋ)
    (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) : ℝ := (1 / ((T : ℝ) * h * φh)) *
      ∑ a ∈ smallBlockFinset T r s l,
        scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F
@[simp, grind =] theorem smallBlockTerm_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s l : ℕ)
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) :
    smallBlockTerm K₁ K₂ h φh r s l X Y u x y F = (1 / ((T : ℝ) * h * φh)) *
      ∑ a ∈ smallBlockFinset T r s l,
        scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F := by rfl
/-- Total normalized small-block sum `Π_{t,T}(y, x) = ∑_{l < T / (r + s)} Π_{l,t,T}(y, x)`. -/
def smallBlockSum (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s : ℕ) (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (T / (r + s)), smallBlockTerm K₁ K₂ h φh r s l X Y u x y F
@[simp, grind =] theorem smallBlockSum_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s : ℕ)
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) :
    smallBlockSum K₁ K₂ h φh r s X Y u x y F =
      ∑ l ∈ Finset.range (T / (r + s)), smallBlockTerm K₁ K₂ h φh r s l X Y u x y F := by rfl
/-- Normalized remainder-block sum `Ξ_{t,T}(y, x)`. -/
def remBlockSum (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s : ℕ) (X : Fin T → ℋ) (Y : Fin T → ℝ)
    (u : ℝ) (x : ℋ) (y F : ℝ) : ℝ := (1 / ((T : ℝ) * h * φh)) * ∑ a ∈ remBlockFinset T r s,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F
@[simp, grind =] theorem remBlockSum_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (r s : ℕ)
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) :
    remBlockSum K₁ K₂ h φh r s X Y u x y F = (1 / ((T : ℝ) * h * φh)) *
      ∑ a ∈ remBlockFinset T r s,
        scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a) (Y a) y F := by rfl
/-- Exact Bernstein decomposition `Z_{t,T} = Λ_{t,T} + Π_{t,T} + Ξ_{t,T}` when `0 < r + s`. -/
theorem nwZ_eq_bigBlockSum_add_smallBlockSum_add_remBlockSum (K₁ K₂ : ℝ → ℝ) (h φh : ℝ)
    {T r s : ℕ} (hrs : 0 < r + s) (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y F : ℝ) :
    nwZ K₁ K₂ h φh X Y u x y F = bigBlockSum K₁ K₂ h φh r s X Y u x y F +
      smallBlockSum K₁ K₂ h φh r s X Y u x y F + remBlockSum K₁ K₂ h φh r s X Y u x y F := by
  rw [nwZ_def, sum_fin_eq_bigBlock_add_smallBlock_add_remBlock hrs, bigBlockSum_def,
    smallBlockSum_def, remBlockSum_def]
  simp only [bigBlockTerm_def, smallBlockTerm_def, ← Finset.mul_sum]; ring

private lemma measurable_nwZTerm_pair [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (h : ℝ) (x : ℋ) (y F : ℝ) : Measurable fun p : ℋ × ℝ ↦ nwZTerm K₂ h x p.1 p.2 y F := by
  simp_rw [nwZTerm_apply]
  exact (hK₂.measurable.comp
    (((continuous_const.dist continuous_id).measurable.comp measurable_fst).div_const h)).mul
    ((Measurable.ite (measurable_snd measurableSet_Iic) measurable_const measurable_const).sub
      measurable_const)
private lemma memLp_nwZTerm_single [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (h : ℝ) {X : Ω₀ → ℋ} (hX : Measurable X) {Y : Ω₀ → ℝ} (hY : Measurable Y)
    (x : ℋ) (y F : ℝ) (p : ℝ≥0∞) : MemLp (fun ω ↦ nwZTerm K₂ h x (X ω) (Y ω) y F) p μ₀ := by
  have hm := (measurable_nwZTerm_pair hK₂ h x y F).comp (hX.prodMk hY)
  refine MemLp.of_bound (hm.aestronglyMeasurable (μ := μ₀)) (K₂ 0 * (1 + |F|))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖nwZTerm K₂ h x (X ω) (Y ω) y F‖ ≤ K₂ 0 * (1 + |F|)
  rw [Real.norm_eq_abs, nwZTerm_apply, abs_mul, scaledKernel_apply, abs_of_nonneg (hK₂.nonneg _)]
  exact mul_le_mul (hK₂.le_at_zero _)
    ((abs_sub _ _).trans (add_le_add_left (by split_ifs <;> norm_num) _))
    (abs_nonneg _) hK₂.pos_zero.le
private lemma memLp_subset_nwZ [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (K₁ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (A : Finset (Fin T))
    {X : Fin T → Ω₀ → ℋ} (hX : ∀ a, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a, Measurable (Y a)) (u : ℝ) (x : ℋ) (y F : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (1 / ((T : ℝ) * h * φh)) * ∑ a ∈ A,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a ω) (Y a ω) y F) p μ₀ := by
  have hsum : MemLp (fun ω ↦ ∑ a ∈ A,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a ω) (Y a ω) y F) p μ₀ := by
    classical
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      exact (((memLp_nwZTerm_single μ₀ hK₂ h (hX a) (hY a) x y F p).const_mul
        (scaledKernel K₁ h (u - rescaledTime T a))).add ih).ae_eq
        (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_insert ha])
  exact hsum.const_mul _
/-- Cauchy–Schwarz second-moment reduction
`𝔼[Z_{t,T}²] ≤ 3 * (𝔼[Λ_{t,T}²] + 𝔼[Π_{t,T}²] + 𝔼[Ξ_{t,T}²])` for `0 < r + s`. -/
theorem integral_nwZ_sq_le_three_mul [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (K₁ : ℝ → ℝ) (h φh : ℝ) {T r s : ℕ} (hrs : 0 < r + s)
    {X : Fin T → Ω₀ → ℋ} (hX : ∀ a, Measurable (X a))
    {Y : Fin T → Ω₀ → ℝ} (hY : ∀ a, Measurable (Y a)) (u : ℝ) (x : ℋ) (y F : ℝ) :
    ∫ ω, (nwZ K₁ K₂ h φh (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F) ^ 2 ∂μ₀ ≤
      3 * ((∫ ω, (bigBlockSum K₁ K₂ h φh r s (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F) ^ 2 ∂μ₀) +
        (∫ ω, (smallBlockSum K₁ K₂ h φh r s (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F) ^ 2 ∂μ₀) +
        (∫ ω, (remBlockSum K₁ K₂ h φh r s (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F) ^ 2 ∂μ₀)) := by
  let b₁ : Ω₀ → ℝ := fun ω ↦ bigBlockSum K₁ K₂ h φh r s (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F
  let b₂ : Ω₀ → ℝ := fun ω ↦ smallBlockSum K₁ K₂ h φh r s (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F
  let b₃ : Ω₀ → ℝ := fun ω ↦ remBlockSum K₁ K₂ h φh r s (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F
  have hsq : ∀ (A : Finset (Fin T)) (g : Ω₀ → ℝ), (∀ ω, g ω = (1 / ((T : ℝ) * h * φh)) * ∑ a ∈ A,
      scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X a ω) (Y a ω) y F) →
      Integrable (fun ω ↦ (g ω) ^ 2) μ₀ := fun A _ hg ↦
    ((memLp_subset_nwZ μ₀ hK₂ K₁ h φh A hX hY u x y F 2).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ (hg ω).symm)).integrable_sq
  have hint_Z := hsq Finset.univ (fun ω ↦ nwZ K₁ K₂ h φh (fun a ↦ X a ω) (fun a ↦ Y a ω) u x y F)
    fun _ ↦ nwZ_apply _ _ _ _ _ _ _ _ _ _
  have h1 := hsq ((Finset.range (T / (r + s))).biUnion (bigBlockFinset T r s)) b₁ fun _ ↦ by
    simp only [b₁, bigBlockSum_def, bigBlockTerm_def, ← Finset.mul_sum,
      Finset.sum_biUnion (pairwiseDisjoint_bigBlockFinset T r s _)]
  have h2 := hsq ((Finset.range (T / (r + s))).biUnion (smallBlockFinset T r s)) b₂ fun _ ↦ by
    simp only [b₂, smallBlockSum_def, smallBlockTerm_def, ← Finset.mul_sum,
      Finset.sum_biUnion (pairwiseDisjoint_smallBlockFinset T r s _)]
  have h3 := hsq (remBlockFinset T r s) b₃ fun _ ↦ remBlockSum_def _ _ _ _ _ _ _ _ _ _ _ _
  have h12 : Integrable (fun ω ↦ (b₁ ω) ^ 2 + (b₂ ω) ^ 2) μ₀ :=
    (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h123 : Integrable (fun ω ↦ ((b₁ ω) ^ 2 + (b₂ ω) ^ 2) + (b₃ ω) ^ 2) μ₀ :=
    (h12.add h3).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine (integral_mono hint_Z (h123.const_mul 3) fun ω ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2])
  dsimp only [b₁, b₂, b₃]; rw [nwZ_eq_bigBlockSum_add_smallBlockSum_add_remBlockSum K₁ K₂ h φh hrs]
  nlinarith [sq_nonneg (b₁ ω - b₂ ω), sq_nonneg (b₁ ω - b₃ ω), sq_nonneg (b₂ ω - b₃ ω)]
end BernsteinBlockSums

/-! ### 3. Canonical Bernstein Block-Size Sequences and Asymptotics -/

section BernsteinBlockSizeAsymptotics
/-- Canonical Bernstein big-block size `r_T = ⌊√(T * h_T * φ(h_T)) / q_T⌋₊`. -/
def bernsteinBigBlockSize (h : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℕ → ℕ) (T : ℕ) : ℕ :=
  ⌊√((T : ℝ) * h T * φ (h T)) / (q T : ℝ)⌋₊
@[simp, grind =] theorem bernsteinBigBlockSize_def (h : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℕ → ℕ) (T : ℕ) :
    bernsteinBigBlockSize h φ q T = ⌊√((T : ℝ) * h T * φ (h T)) / (q T : ℝ)⌋₊ := by rfl
/-- Canonical Bernstein small-block size `s_T = max 1 (Nat.sqrt r_T)`. -/
def bernsteinSmallBlockSize (h : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℕ → ℕ) (T : ℕ) : ℕ :=
  max 1 (Nat.sqrt (bernsteinBigBlockSize h φ q T))
@[simp, grind =] theorem bernsteinSmallBlockSize_def (h : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℕ → ℕ) (T : ℕ) :
    bernsteinSmallBlockSize h φ q T = max 1 (Nat.sqrt (bernsteinBigBlockSize h φ q T)) := by rfl
/-- Every `bernsteinSmallBlockSize h φ q T` is at least `1`. -/
theorem one_le_bernsteinSmallBlockSize (h : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℕ → ℕ) (T : ℕ) :
    1 ≤ bernsteinSmallBlockSize h φ q T := le_max_left 1 _
/-- Under `IsRegularBandwidth` and `IsBlockingSeq`, `bernsteinBigBlockSize h φ q T → ∞`. -/
theorem tendsto_bernsteinBigBlockSize_atTop {h : ℕ → ℝ} {φ : ℝ → ℝ} {q : ℕ → ℕ}
    (hb : IsRegularBandwidth h φ) (hq : IsBlockingSeq h φ q) :
    Tendsto (fun T ↦ (bernsteinBigBlockSize h φ q T : ℝ)) atTop atTop := by
  let u : ℕ → ℝ := fun T ↦ (q T : ℝ) / √((T : ℝ) * h T * φ (h T))
  have hu_pos : ∀ᶠ T in atTop, 0 < u T := by
    filter_upwards [hb.tendsto_mul_atTop.eventually_gt_atTop 0] with T hpos
    exact div_pos (Nat.cast_pos.mpr (hq.pos T)) (Real.sqrt_pos.mpr hpos)
  refine tendsto_atTop_mono (fun T ↦ by simpa [bernsteinBigBlockSize_def, u, inv_div] using
      (Nat.sub_one_lt_floor (√((T : ℝ) * h T * φ (h T)) / (q T : ℝ))).le)
    (tendsto_atTop_add_const_right atTop (-1) (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hq.tendsto_div_sqrt_zero, hu_pos⟩)))
/-- Eventually `1 ≤ bernsteinBigBlockSize h φ q T`. -/
theorem eventually_one_le_bernsteinBigBlockSize {h : ℕ → ℝ} {φ : ℝ → ℝ} {q : ℕ → ℕ}
    (hb : IsRegularBandwidth h φ) (hq : IsBlockingSeq h φ q) :
    ∀ᶠ T in atTop, 1 ≤ bernsteinBigBlockSize h φ q T := by
  filter_upwards [(tendsto_bernsteinBigBlockSize_atTop hb hq).eventually_ge_atTop 1] with T hT
  exact_mod_cast hT
/-- Under `IsBlockingSeq`, `r_T / √(T * h_T * φ(h_T)) → 0`. -/
theorem tendsto_bernsteinBigBlockSize_div_sqrt_zero {h : ℕ → ℝ} {φ : ℝ → ℝ} {q : ℕ → ℕ}
    (hq : IsBlockingSeq h φ q) :
    Tendsto (fun T ↦ (bernsteinBigBlockSize h φ q T : ℝ) / √((T : ℝ) * h T * φ (h T)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hq.tendsto_atTop)
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (Filter.Eventually.of_forall fun T ↦ ?_)
  have hq_pos : (0 : ℝ) < (q T : ℝ) := Nat.cast_pos.mpr (hq.pos T)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg ((T : ℝ) * h T * φ (h T))) with hs0 | hs_pos
  · rw [← hs0, div_zero]; positivity
  · exact (div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg hs_pos.le hq_pos.le))
      hs_pos.le).trans_eq (by rw [div_div, mul_comm (q T : ℝ), ← div_div, div_self hs_pos.ne'])
/-- Under `IsSmallBallProcess`, `IsRegularBandwidth`, and `IsBlockingSeq`, `r_T / T → 0`. -/
theorem tendsto_bernsteinBigBlockSize_div_T_zero
    {ℋ : Type*} [PseudoMetricSpace ℋ] {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ} {μ : ∀ T : ℕ, Measure (Ω T)}
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ) {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) :
    Tendsto (fun T ↦ (bernsteinBigBlockSize h φ q T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  have hφ_zero : Tendsto (fun T : ℕ ↦ φ (h T)) atTop (𝓝 0) :=
    hsb.tendsto_φ_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hb.tendsto_zero, hb.eventually_pos⟩)
  have hinvT := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hrad : Tendsto (fun T : ℕ ↦ √(h T * φ (h T) * (1 / (T : ℝ)))) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]; refine (Real.continuous_sqrt.tendsto 0).comp ?_
    rw [show (0 : ℝ) = 0 * 0 * 0 by ring]; exact (hb.tendsto_zero.mul hφ_zero).mul hinvT
  have h0 : Tendsto (fun T ↦ ((bernsteinBigBlockSize h φ q T : ℝ) / √((T : ℝ) * h T * φ (h T))) *
      √(h T * φ (h T) * (1 / (T : ℝ)))) atTop (𝓝 (0 * 0)) :=
    (tendsto_bernsteinBigBlockSize_div_sqrt_zero hq).mul hrad
  rw [zero_mul] at h0; refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos] with T hT1 hhT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hh_pos : 0 < h T := hhT.1; have hφ_pos : 0 < φ (h T) := hsb.φ_pos (h T) hhT
  have hsq_eq : √(h T * φ (h T) * (1 / (T : ℝ))) / √((T : ℝ) * h T * φ (h T)) = 1 / (T : ℝ) := by
    rw [← Real.sqrt_div (by positivity),
      show h T * φ (h T) * (1 / (T : ℝ)) / ((T : ℝ) * h T * φ (h T)) = (1 / (T : ℝ)) ^ 2 by
        field_simp, Real.sqrt_sq (by positivity)]
  change _ = _ / _; rw [div_mul_eq_mul_div, mul_div_assoc, hsq_eq, mul_one_div]
/-- Under `IsRegularBandwidth` and `IsBlockingSeq`, `s_T / r_T → 0`. -/
theorem tendsto_bernsteinSmallBlockSize_div_big_zero {h : ℕ → ℝ} {φ : ℝ → ℝ} {q : ℕ → ℕ}
    (hb : IsRegularBandwidth h φ) (hq : IsBlockingSeq h φ q) :
    Tendsto (fun T ↦ (bernsteinSmallBlockSize h φ q T : ℝ) / (bernsteinBigBlockSize h φ q T : ℝ))
      atTop (𝓝 0) := by
  have htop : Tendsto (fun T ↦ √(bernsteinBigBlockSize h φ q T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_bernsteinBigBlockSize_atTop hb hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop)
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_one_le_bernsteinBigBlockSize hb hq] with T hr1
  set r := bernsteinBigBlockSize h φ q T
  have hs_eq : bernsteinSmallBlockSize h φ q T = Nat.sqrt r :=
    max_eq_right (Nat.le_sqrt.mpr (by omega))
  have hnsqrt : (Nat.sqrt r : ℝ) ≤ √(r : ℝ) := (Real.le_sqrt (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hsr_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr_pos
  rw [hs_eq]; refine (div_le_div_of_nonneg_right hnsqrt hr_pos.le).trans_eq ?_
  rw [div_eq_iff hr_pos.ne', one_div_mul_eq_div, eq_div_iff hsr_pos.ne',
    Real.mul_self_sqrt hr_pos.le]
end BernsteinBlockSizeAsymptotics

/-! ### 4. Davydov Variance Bounds, Block Second Moments, and Numerator Rate -/

section SecondMomentBounds
variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
  {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
  {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
  {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {Y : ∀ T : ℕ, Fin T → Ω T → ℝ}
  {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
  {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} {L_F : ℝ}
  {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
  {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}

private abbrev pairArr (X : ∀ T : ℕ, Fin T → Ω T → ℋ) (Y : ∀ T : ℕ, Fin T → Ω T → ℝ)
    (T : ℕ) (s : Fin T) (ω : Ω T) : ℋ × ℝ := (X T s ω, Y T s ω)
private abbrev nwWTerm (K₁ K₂ : ℝ → ℝ) (X : ∀ T : ℕ, Fin T → Ω T → ℋ)
    (Y : ∀ T : ℕ, Fin T → Ω T → ℝ) (T : ℕ) (h u : ℝ) (x : ℋ) (y F : ℝ) (a : Fin T) (ω : Ω T) :
    ℝ := scaledKernel K₁ h (u - rescaledTime T a) * nwZTerm K₂ h x (X T a ω) (Y T a ω) y F
private abbrev mixTailSum (X : ∀ T : ℕ, Fin T → Ω T → ℋ) (Y : ∀ T : ℕ, Fin T → Ω T → ℝ)
    (μ : ∀ T : ℕ, Measure (Ω T)) (p ζ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * (arrayBetaMixing (pairArr X Y) μ (k + 1)) ^ (1 - 2 / p)

private lemma abs_cov_weighted_nwZTerm_le (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing (pairArr X Y) μ A γ p ζ)
    (T : ℕ) (h u : ℝ) (x : ℋ) (y : ℝ) {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (a b : Fin T) :
    |cov[nwWTerm K₁ K₂ X Y T h u x y F a, nwWTerm K₁ K₂ X Y T h u x y F b; μ T]| ≤
      (8 * ((L₁ * C₁) ^ 2 * (K₂ 0) ^ 2)) *
        (arrayBetaMixing (pairArr X Y) μ (Int.natAbs ((a : ℤ) - (b : ℤ)))) ^ (1 - 2 / p) := by
  let f : ℋ × ℝ → ℝ := fun z ↦ nwZTerm K₂ h x z.1 z.2 y F; let k := Int.natAbs ((a : ℤ) - (b : ℤ))
  have hf : Measurable f := measurable_nwZTerm_pair hK₂ h x y F
  have hMem : ∀ s : Fin T, MemLp (f ∘ pairArr X Y T s) (ENNReal.ofReal p) (μ T) := fun s ↦
    memLp_nwZTerm_single (μ T) hK₂ h (measurable_fst.comp (hmix.measurable_W T s))
      (measurable_snd.comp (hmix.measurable_W T s)) x y F (ENNReal.ofReal p)
  have hdav := abs_covariance_comp_le_eight_mul_rowBetaMixing_rpow_self (hmix.measurable_W T) hf hf
    (le_rfl : k ≤ _) hmix.two_lt_p (hMem a) (hMem b)
  have hnorm : ∀ s : Fin T,
      (eLpNorm (f ∘ pairArr X Y T s) (ENNReal.ofReal p) (μ T)).toReal ≤ K₂ 0 := fun s ↦ by
    have hle := eLpNorm_le_of_ae_bound (μ := μ T) (p := ENNReal.ofReal p)
      ((hf.comp (hmix.measurable_W T s)).aestronglyMeasurable (μ := μ T))
      (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
        ((abs_nwZTerm_le hK₂.nonneg h x (X T s ω) (Y T s ω) y hF0 hF1).trans (hK₂.le_at_zero _)))
    rw [measure_univ, ENNReal.one_rpow, one_mul] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal hK₂.pos_zero.le)
  have hbeta := Real.rpow_le_rpow (rowBetaMixing_nonneg (pairArr X Y T) (μ T) k)
    (rowBetaMixing_le_arrayBetaMixing hmix.measurable_W T k) hmix.one_sub_two_div_pos.le
  have hK₁_nn : ∀ v, 0 ≤ scaledKernel K₁ h v := fun _ ↦ by
    simpa [scaledKernel_apply] using hK₁.nonneg _
  have hK₁_le : ∀ v, scaledKernel K₁ h v ≤ L₁ * C₁ := fun _ ↦ by
    simpa [scaledKernel_apply] using hK₁.le_mul _
  have hα_prod : scaledKernel K₁ h (u - rescaledTime T a) *
      scaledKernel K₁ h (u - rescaledTime T b) ≤ (L₁ * C₁) ^ 2 := by
    rw [sq]; exact mul_le_mul (hK₁_le _) (hK₁_le _) (hK₁_nn _)
      (mul_nonneg hK₁.L₁_nonneg hK₁.C₁_pos.le)
  have hK₂_prod : (eLpNorm (f ∘ pairArr X Y T a) (ENNReal.ofReal p) (μ T)).toReal *
      (eLpNorm (f ∘ pairArr X Y T b) (ENNReal.ofReal p) (μ T)).toReal ≤ (K₂ 0) ^ 2 := by
    rw [sq]; exact mul_le_mul (hnorm a) (hnorm b) ENNReal.toReal_nonneg hK₂.pos_zero.le
  change |cov[fun ω ↦ scaledKernel K₁ h (u - rescaledTime T a) * (f ∘ pairArr X Y T a) ω,
    fun ω ↦ scaledKernel K₁ h (u - rescaledTime T b) * (f ∘ pairArr X Y T b) ω; μ T]| ≤ _
  rw [covariance_const_mul_left, covariance_const_mul_right, abs_mul, abs_mul,
    abs_of_nonneg (hK₁_nn _), abs_of_nonneg (hK₁_nn _), ← mul_assoc]
  have hcov_le : |cov[f ∘ pairArr X Y T a, f ∘ pairArr X Y T b; μ T]| ≤
      8 * (K₂ 0) ^ 2 * (arrayBetaMixing (pairArr X Y) μ k) ^ (1 - 2 / p) :=
    (hdav.trans_eq (mul_assoc _ _ _)).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hbeta (by positivity)) hK₂_prod
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (arrayBetaMixing_nonneg (pairArr X Y) μ k) _))).trans_eq (by ring))
  exact (mul_le_mul hα_prod hcov_le (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
private lemma sum_block_cov_le (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing (pairArr X Y) μ A γ p ζ)
    (T : ℕ) (B : Finset (Fin T)) (h u : ℝ) (x : ℋ) (y : ℝ) {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    (∑ a ∈ B, ∑ b ∈ B, cov[nwWTerm K₁ K₂ X Y T h u x y F a, nwWTerm K₁ K₂ X Y T h u x y F b; μ T]) ≤
      (B.card : ℝ) * ((L₁ * C₁) ^ 2 * (K₂ 0) ^ 2) * (1 + 16 * mixTailSum X Y μ p ζ) := by
  let W := nwWTerm K₁ K₂ X Y T h u x y F; let C₀ : ℝ := (L₁ * C₁) ^ 2 * (K₂ 0) ^ 2
  have hW_m : ∀ a : Fin T, Measurable (W a) := fun a ↦
    ((measurable_nwZTerm_pair hK₂ h x y F).comp (hmix.measurable_W T a)).const_mul _
  have hsplit : (∑ a ∈ B, ∑ b ∈ B, cov[W a, W b; μ T]) =
      (∑ a ∈ B, Var[W a; μ T]) + (∑ a ∈ B, ∑ b ∈ B.erase a, cov[W a, W b; μ T]) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.add_sum_erase B _ ha, covariance_self (hW_m a).aemeasurable]
  have hdiag : (∑ a ∈ B, Var[W a; μ T]) ≤ (B.card : ℝ) * C₀ :=
    (Finset.sum_le_sum fun a _ ↦ show Var[W a; μ T] ≤ C₀ by
      dsimp [W, nwWTerm]; rw [variance_const_mul]
      have hα_sq : (scaledKernel K₁ h (u - rescaledTime T a)) ^ 2 ≤ (L₁ * C₁) ^ 2 := sq_le_sq.mpr
        (by rw [scaledKernel_apply, abs_of_nonneg (hK₁.nonneg _),
              abs_of_nonneg (mul_nonneg hK₁.L₁_nonneg hK₁.C₁_pos.le)]; exact hK₁.le_mul _)
      have hint := (memLp_nwZTerm_single (μ T) hK₂ h (measurable_fst.comp (hmix.measurable_W T a))
        (measurable_snd.comp (hmix.measurable_W T a)) x y F 2).integrable_sq
      have hv_z : Var[fun ω ↦ nwZTerm K₂ h x (X T a ω) (Y T a ω) y F; μ T] ≤ (K₂ 0) ^ 2 :=
        (variance_le_expectation_sq (((measurable_nwZTerm_pair hK₂ h x y F).comp
          (hmix.measurable_W T a)).aestronglyMeasurable (μ := μ T))).trans
          ((integral_mono hint (integrable_const _) fun ω ↦ sq_le_sq.mpr (by
            rw [abs_of_pos hK₂.pos_zero]
            exact (abs_nwZTerm_le hK₂.nonneg h x (X T a ω) (Y T a ω) y hF0 hF1).trans
              (hK₂.le_at_zero _))).trans_eq (by simp))
      exact mul_le_mul hα_sq hv_z (variance_nonneg _ _) (sq_nonneg _)).trans_eq (by simp)
  have h1 : (∑ a ∈ B, ∑ b ∈ B.erase a, cov[W a, W b; μ T]) ≤ (8 * C₀) * ∑ a ∈ B, ∑ b ∈ B.erase a,
      (arrayBetaMixing (pairArr X Y) μ (Int.natAbs ((a : ℤ) - (b : ℤ)))) ^ (1 - 2 / p) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      (le_abs_self _).trans (abs_cov_weighted_nwZTerm_le hK₁ hK₂ hmix T h u x y hF0 hF1 a b)
  have hoff : (∑ a ∈ B, ∑ b ∈ B.erase a, cov[W a, W b; μ T]) ≤
      16 * (B.card : ℝ) * C₀ * mixTailSum X Y μ p ζ :=
    (h1.trans (mul_le_mul_of_nonneg_left (sum_offDiag_lag_le B hmix.ζ_pos.le
      (fun k ↦ Real.rpow_nonneg (arrayBetaMixing_nonneg (pairArr X Y) μ k) _) hmix.summable_beta)
      (by positivity))).trans_eq (by dsimp [mixTailSum]; ring)
  rw [hsplit]; linarith
private theorem variance_separated_block_family_le (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing (pairArr X Y) μ A γ p ζ)
    {T : ℕ} (hT : 1 ≤ T) (v : ℕ) (B : ℕ → Finset (Fin T))
    (hdisj : (↑(Finset.range v) : Set ℕ).PairwiseDisjoint B) {g : ℕ} (hg : 1 ≤ g)
    (hsep : ∀ l₁ ∈ Finset.range v, ∀ l₂ ∈ Finset.range v, l₁ ≠ l₂ →
      ∀ a ∈ B l₁, ∀ b ∈ B l₂, g < Int.natAbs ((a : ℤ) - (b : ℤ)))
    {h φh : ℝ} (hh : 0 < h) (hφ : 0 < φh) (u : ℝ) (x : ℋ) (y : ℝ)
    {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    Var[fun ω ↦ ∑ l ∈ Finset.range v, (1 / ((T : ℝ) * h * φh)) *
        ∑ a ∈ B l, nwWTerm K₁ K₂ X Y T h u x y F a ω; μ T] ≤
      (L₁ * C₁) ^ 2 * (K₂ 0) ^ 2 * (1 + 16 * (1 + 1 / (g : ℝ) ^ ζ) * mixTailSum X Y μ p ζ) /
        ((T : ℝ) * h ^ 2 * φh ^ 2) := by
  let W := nwWTerm K₁ K₂ X Y T h u x y F; let U : Finset (Fin T) := (Finset.range v).biUnion B
  have hW_lp : ∀ a : Fin T, MemLp (W a) 2 (μ T) := fun a ↦
    (memLp_nwZTerm_single (μ T) hK₂ h (measurable_fst.comp (hmix.measurable_W T a))
      (measurable_snd.comp (hmix.measurable_W T a)) x y F 2).const_mul _
  rw [show (fun ω ↦ ∑ l ∈ Finset.range v, (1 / ((T : ℝ) * h * φh)) * ∑ a ∈ B l, W a ω) =
      fun ω ↦ (1 / ((T : ℝ) * h * φh)) * ∑ a ∈ U, W a ω from
    funext fun _ ↦ by rw [← Finset.mul_sum, Finset.sum_biUnion hdisj],
    variance_const_mul, variance_fun_sum' (fun a _ ↦ hW_lp a)]
  let M_β := mixTailSum X Y μ p ζ; let C₀ : ℝ := (L₁ * C₁) ^ 2 * (K₂ 0) ^ 2
  let w : ℕ → ℝ := fun k ↦ (arrayBetaMixing (pairArr X Y) μ k) ^ (1 - 2 / p)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg (arrayBetaMixing_nonneg _ μ k) _
  have hMβ_nn : 0 ≤ M_β := tsum_weighted_arrayBetaMixing_nonneg (pairArr X Y) μ p ζ
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let S_in := ∑ l ∈ Finset.range v, ∑ a ∈ B l, ∑ b ∈ B l, cov[W a, W b; μ T]
  let S_cr := ∑ l₁ ∈ Finset.range v, ∑ l₂ ∈ (Finset.range v).erase l₁,
    ∑ a ∈ B l₁, ∑ b ∈ B l₂, cov[W a, W b; μ T]
  have hsplit : (∑ a ∈ U, ∑ b ∈ U, cov[W a, W b; μ T]) = S_in + S_cr := by
    dsimp only [U, S_in, S_cr]; simp_rw [Finset.sum_biUnion hdisj]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    rw [Finset.sum_comm (s := B l₁) (t := Finset.range v),
      ← Finset.add_sum_erase (Finset.range v) _ hl₁,
      Finset.sum_comm (s := (Finset.range v).erase l₁) (t := B l₁)]
  have hU_card : (U.card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin T)
  have hwithin : S_in ≤ (T : ℝ) * C₀ * (1 + 16 * M_β) := by
    have h1 : S_in ≤ ∑ l ∈ Finset.range v, ((B l).card : ℝ) * (C₀ * (1 + 16 * M_β)) :=
      Finset.sum_le_sum fun l _ ↦
        (sum_block_cov_le hK₁ hK₂ hmix T (B l) h u x y hF0 hF1).trans_eq (by ring)
    rw [← Finset.sum_mul, show (∑ l ∈ Finset.range v, ((B l).card : ℝ)) = (U.card : ℝ) by
      exact_mod_cast (Finset.card_biUnion hdisj).symm] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_right hU_card (by positivity))).trans_eq (by ring)
  have hper : ∀ l₁ ∈ Finset.range v,
      (∑ l₂ ∈ (Finset.range v).erase l₁, ∑ a ∈ B l₁, ∑ b ∈ B l₂, cov[W a, W b; μ T]) ≤
      ∑ a ∈ B l₁, ∑ b ∈ Finset.univ.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))),
        (8 * C₀) * w (Int.natAbs ((a : ℤ) - (b : ℤ))) := fun l₁ hl₁ ↦ by
    rw [Finset.sum_comm (s := (Finset.range v).erase l₁) (t := B l₁)]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hdisj_er : (↑((Finset.range v).erase l₁) : Set ℕ).PairwiseDisjoint B :=
      hdisj.subset fun _ hz ↦ Finset.mem_of_mem_erase hz
    refine ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun b _ ↦ (le_abs_self _).trans
      (abs_cov_weighted_nwZTerm_le hK₁ hK₂ hmix T h u x y hF0 hF1 a b)).trans_eq
      (Finset.sum_biUnion hdisj_er).symm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_)
        (fun _ _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) hC₀_nn) (hw_nn _)))
    rcases Finset.mem_biUnion.mp hb with ⟨l₂, hl₂, hb_l₂⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      hsep l₁ hl₁ l₂ (Finset.mem_of_mem_erase hl₂) (Finset.ne_of_mem_erase hl₂).symm a ha b hb_l₂⟩
  have hinner : S_cr ≤ (8 * C₀) * ∑ a ∈ (Finset.univ : Finset (Fin T)),
      ∑ b ∈ Finset.univ.filter (fun b : Fin T ↦ g < Int.natAbs ((a : ℤ) - (b : ℤ))),
        w (Int.natAbs ((a : ℤ) - (b : ℤ))) :=
    (((Finset.sum_le_sum hper).trans_eq (Finset.sum_biUnion hdisj).symm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) hC₀_nn)
          (hw_nn _)))).trans_eq (by simp_rw [← Finset.mul_sum])
  have hfar := sum_far_lag_le (Finset.univ : Finset (Fin T)) hg hmix.ζ_pos.le hw_nn
    hmix.summable_beta
  simp only [Finset.card_univ, Fintype.card_fin] at hfar
  have hcross : S_cr ≤ 16 * (T : ℝ) * C₀ * (1 / (g : ℝ) ^ ζ) * M_β :=
    hinner.trans ((mul_le_mul_of_nonneg_left hfar (mul_nonneg (by norm_num) hC₀_nn)).trans_eq
      (by dsimp [M_β, mixTailSum]; ring))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (add_le_add hwithin hcross) (sq_nonneg _)).trans_eq ?_
  dsimp [C₀, M_β]; field_simp; ring

private theorem sq_integral_subset_nwZ_le
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F)
    (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁) (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {T : ℕ} (hT : 1 ≤ T) (A : Finset (Fin T)) {h R : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (hh1 : h ≤ 1)
    (hR_nn : 0 ≤ R) (t : Fin T) (hriem : (1 / ((T : ℝ) * h)) *
      ∑ a : Fin T, scaledKernel K₁ h (rescaledTime T t - rescaledTime T a) ≤ R)
    {x : ℋ} (hx : x ∈ S) (y : ℝ) :
    (∫ ω, (1 / ((T : ℝ) * h * φ h)) *
        ∑ a ∈ A, nwWTerm K₁ K₂ X Y T h (rescaledTime T t) x y (cdf (πStar T t x) y) a ω ∂(μ T)) ^
        2 ≤ 2 * (R * (C₁ + 1) * L_F) ^ 2 *
          ((L₂ * C_U ^ (1 / ρ)) ^ 2 + (K₂ 0 * C_high * ψ_max) ^ 2) *
          (1 / ((T : ℝ) * h ^ 2 * (φ h) ^ 2) + h ^ 2) := by
  set F := cdf (πStar T t x) y; set u := rescaledTime T t
  set I : ℝ := ∫ ω, (1 / ((T : ℝ) * h * φ h)) * ∑ a ∈ A, nwWTerm K₁ K₂ X Y T h u x y F a ω ∂(μ T)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hh_pos : 0 < h := hh.1; have hφ_pos : 0 < φ h := hsb.φ_pos h hh
  have hK₂_pos : 0 < K₂ 0 := hK₂.pos_zero
  have hC_high_pos : 0 < C_high := hsb.C_low_pos.trans_le hsb.C_low_le_C_high
  have hψ_max_pos : 0 < ψ_max := hsb.ψ_min_pos.trans_le hsb.ψ_min_le_ψ_max
  have hterm_int : ∀ a : Fin T, Integrable (nwWTerm K₁ K₂ X Y T h u x y F a) (μ T) := fun a ↦
    ((memLp_nwZTerm_single (μ T) hK₂ h (hlaw.measurable_X T a) (hlaw.measurable_Y T a) x y F 1
      ).const_mul _).integrable le_rfl
  have hint_eq : I = (1 / ((T : ℝ) * h * φ h)) * ∑ a ∈ A, scaledKernel K₁ h (u - rescaledTime T a) *
      ∫ ω, nwZTerm K₂ h x (X T a ω) (Y T a ω) y F ∂(μ T) := by
    dsimp only [I, nwWTerm]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum A fun a _ ↦ hterm_int a]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  let M₁ : ℝ := L₂ * C_U ^ (1 / ρ); let M₂ : ℝ := K₂ 0 * C_high * ψ_max
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg hK₂.L₂_nonneg (Real.rpow_nonneg hls.C_U_pos.le _)
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (mul_nonneg hK₂_pos.le hC_high_pos.le) hψ_max_pos.le
  have heach : ∀ a : Fin T,
      |scaledKernel K₁ h (u - rescaledTime T a) *
          ∫ ω, nwZTerm K₂ h x (X T a ω) (Y T a ω) y F ∂(μ T)| ≤
        (C₁ + 1) * L_F * scaledKernel K₁ h (u - rescaledTime T a) *
          (M₁ / (T : ℝ) + M₂ * h * φ h) := fun a ↦ by
    simp_rw [nwZTerm_apply]
    have hb := expected_kernel_mul_indicator_sub_cdf_le hls hρ hlaw hK₁ hK₂ hsb hx hh T t a y
    have hψ_le : K₂ 0 * C_high * h * φ h * ψ x ≤ M₂ * h * φ h :=
      (mul_le_mul_of_nonneg_left (hsb.ψ_bounds x hx).2 (by positivity)).trans_eq
        (by dsimp [M₂]; ring)
    have hK₁_nn : 0 ≤ scaledKernel K₁ h (u - rescaledTime T a) := by
      simpa [scaledKernel_apply] using hK₁.nonneg _
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (mul_nonneg (by linarith [hK₁.C₁_pos]) hlaw.L_F_nonneg) hK₁_nn))
  let K : ℝ := R * (C₁ + 1) * L_F
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hR_nn (by linarith [hK₁.C₁_pos])) hlaw.L_F_nonneg
  have habs_le : |I| ≤ K * (M₁ / ((T : ℝ) * φ h) + M₂ * h) := by
    rw [hint_eq, abs_mul, abs_of_pos (by positivity)]
    have h1 : (1 / ((T : ℝ) * h * φ h)) * |∑ a ∈ A, scaledKernel K₁ h (u - rescaledTime T a) *
        ∫ ω, nwZTerm K₂ h x (X T a ω) (Y T a ω) y F ∂(μ T)| ≤
        ((1 / ((T : ℝ) * h)) * ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a)) *
          ((C₁ + 1) * L_F * (M₁ / ((T : ℝ) * φ h) + M₂ * h)) := by
      refine (mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)).trans
        (Finset.sum_le_sum fun a _ ↦ heach a)) (by positivity)).trans_eq ?_
      rw [show (∑ a : Fin T, (C₁ + 1) * L_F * scaledKernel K₁ h (u - rescaledTime T a) *
            (M₁ / (T : ℝ) + M₂ * h * φ h)) =
          (∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a)) *
            ((C₁ + 1) * L_F * (M₁ / (T : ℝ) + M₂ * h * φ h)) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      field_simp
    exact (h1.trans (mul_le_mul_of_nonneg_right hriem (mul_nonneg
      (mul_nonneg (by linarith [hK₁.C₁_pos]) hlaw.L_F_nonneg) (by positivity)))).trans_eq
      (by dsimp [K]; ring)
  have hsq1 : I ^ 2 ≤ 2 * K ^ 2 * (M₁ ^ 2 * (1 / ((T : ℝ) ^ 2 * (φ h) ^ 2)) + M₂ ^ 2 * h ^ 2) := by
    have hle : I ^ 2 ≤ (K * (M₁ / ((T : ℝ) * φ h) + M₂ * h)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg hK_nn (by positivity))]
        exact habs_le)
    have hcs : (M₁ / ((T : ℝ) * φ h) + M₂ * h) ^ 2 ≤
        2 * (M₁ ^ 2 * (1 / ((T : ℝ) ^ 2 * (φ h) ^ 2)) + M₂ ^ 2 * h ^ 2) := by
      have : (M₁ / ((T : ℝ) * φ h)) ^ 2 = M₁ ^ 2 * (1 / ((T : ℝ) ^ 2 * (φ h) ^ 2)) := by ring
      nlinarith [sq_nonneg (M₁ / ((T : ℝ) * φ h) - M₂ * h)]
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg K)]
  have hdiv_le : 1 / ((T : ℝ) ^ 2 * (φ h) ^ 2) ≤ 1 / ((T : ℝ) * h ^ 2 * (φ h) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right
      (by have hh2 : h ^ 2 ≤ 1 := by nlinarith
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          nlinarith) (sq_nonneg _))
  have hmid : M₁ ^ 2 * (1 / ((T : ℝ) ^ 2 * (φ h) ^ 2)) + M₂ ^ 2 * h ^ 2 ≤
      (M₁ ^ 2 + M₂ ^ 2) * (1 / ((T : ℝ) * h ^ 2 * (φ h) ^ 2) + h ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg M₁),
      show 0 ≤ M₁ ^ 2 * h ^ 2 by positivity,
      show 0 ≤ M₂ ^ 2 * (1 / ((T : ℝ) * h ^ 2 * (φ h) ^ 2)) by positivity]
  exact (hsq1.trans (mul_le_mul_of_nonneg_left hmid (by positivity))).trans_eq
    (by dsimp [K, M₁, M₂]; ring)

section AsymptoticBlocks
variable {h : ℕ → ℝ} {A γ p ζ : ℝ}

private lemma eventually_separated_block_family_sq_le
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hb : IsRegularBandwidth h φ) (hmix : IsArithmeticBetaMixing (pairArr X Y) μ A γ p ζ)
    (v : ℕ → ℕ) (B : ∀ T : ℕ, ℕ → Finset (Fin T))
    (hdisj : ∀ T, (↑(Finset.range (v T)) : Set ℕ).PairwiseDisjoint (B T))
    {g : ℕ → ℕ} (hg : ∀ᶠ T in atTop, 1 ≤ g T)
    (hsep : ∀ (T : ℕ), ∀ l₁ ∈ Finset.range (v T), ∀ l₂ ∈ Finset.range (v T), l₁ ≠ l₂ →
      ∀ a ∈ B T l₁, ∀ b ∈ B T l₂, g T < Int.natAbs ((a : ℤ) - (b : ℤ)))
    (Bfn : ∀ T : ℕ, Fin T → ℋ → ℝ → Ω T → ℝ)
    (hB_eq : ∀ (T : ℕ) (t : Fin T) (x : ℋ) (y : ℝ), Bfn T t x y = fun ω ↦
      ∑ l ∈ Finset.range (v T), (1 / ((T : ℝ) * h T * φ (h T))) * ∑ a ∈ B T l,
        nwWTerm K₁ K₂ X Y T (h T) (rescaledTime T t) x y (cdf (πStar T t x) y) a ω) :
    ∃ C_blk : ℝ, 0 < C_blk ∧ ∀ᶠ T in atTop,
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S, ∀ y : ℝ,
        ∫ ω, (Bfn T t x y ω) ^ 2 ∂(μ T) ≤
          C_blk * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2) := by
  let R : ℝ := 1 + 2 * L₁ * (C₁ + 1); let M_β := mixTailSum X Y μ p ζ
  have hR_nn : 0 ≤ R := add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg zero_le_two hK₁.L₁_nonneg) (by linarith [hK₁.C₁_pos]))
  have hMβ_nn : 0 ≤ M_β := tsum_weighted_arrayBetaMixing_nonneg (pairArr X Y) μ p ζ
  let C_var : ℝ := (L₁ * C₁) ^ 2 * (K₂ 0) ^ 2 * (1 + 32 * M_β)
  have hCv_nn : 0 ≤ C_var := mul_nonneg (by positivity) (by linarith)
  have hφ_zero : Tendsto (fun T : ℕ ↦ φ (h T)) atTop (𝓝 0) :=
    hsb.tendsto_φ_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hb.tendsto_zero, hb.eventually_pos⟩)
  have hTh_top : Tendsto (fun T : ℕ ↦ (T : ℝ) * h T) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hb.tendsto_mul_atTop
    filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos,
      hφ_zero.eventually (Iic_mem_nhds zero_lt_one)] with T hT1 hhT hφ1
    exact mul_le_of_le_one_right (mul_pos (Nat.cast_pos.mpr hT1) hhT.1).le hφ1
  refine ⟨C_var + 2 * (R * (C₁ + 1) * L_F) ^ 2 *
    ((L₂ * C_U ^ (1 / ρ)) ^ 2 + (K₂ 0 * C_high * ψ_max) ^ 2) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos,
    hb.tendsto_zero.eventually (Iic_mem_nhds zero_lt_one), hTh_top.eventually_ge_atTop 1, hg] with
    T hT1 hhT hh1 hTh1 hg1 t ht x hx y
  have hriem : (1 / ((T : ℝ) * h T)) * ∑ a : Fin T,
      scaledKernel K₁ (h T) (rescaledTime T t - rescaledTime T a) ≤ R := by
    refine (timeKernel_riemann_sum_le hK₁ hT1 hhT.1 ht).trans ?_
    nlinarith [hK₁.L₁_nonneg, div_le_self hK₁.C₁_pos.le hTh1,
      div_le_one_of_le₀ (by nlinarith : 1 ≤ (T : ℝ) ^ 2 * (h T) ^ 2) (by positivity)]
  have hprob : IsProbabilityMeasure (πStar T t x) :=
    @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ (hlaw.isMarkov T t) x
  let U : Finset (Fin T) := (Finset.range (v T)).biUnion (B T)
  have hB_bi : Bfn T t x y = fun ω ↦ (1 / ((T : ℝ) * h T * φ (h T))) * ∑ a ∈ U,
      nwWTerm K₁ K₂ X Y T (h T) (rescaledTime T t) x y (cdf (πStar T t x) y) a ω :=
    (hB_eq T t x y).trans (funext fun _ ↦ by rw [← Finset.mul_sum, Finset.sum_biUnion (hdisj T)])
  have hv := variance_eq_sub (hB_bi ▸ memLp_subset_nwZ (μ T) hK₂ K₁ (h T) (φ (h T)) U
    (hlaw.measurable_X T) (hlaw.measurable_Y T) (rescaledTime T t) x y (cdf (πStar T t x) y) 2)
  change Var[Bfn T t x y; μ T] =
    (∫ ω, (Bfn T t x y ω) ^ 2 ∂(μ T)) - (∫ ω, Bfn T t x y ω ∂(μ T)) ^ 2 at hv
  have hbias := hB_bi ▸ sq_integral_subset_nwZ_le hls hρ hlaw hK₁ hK₂ hsb hT1 U hhT hh1 hR_nn t
    hriem hx y
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hh_pos : 0 < h T := hhT.1; have hφ_pos : 0 < φ (h T) := hsb.φ_pos (h T) hhT
  have hg_pow : 1 / (g T : ℝ) ^ ζ ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_rpow (by exact_mod_cast hg1) hmix.ζ_pos.le) (by positivity)
  have hv_le : Var[Bfn T t x y; μ T] ≤ C_var * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2)) := by
    rw [hB_eq T t x y]
    refine (variance_separated_block_family_le hK₁ hK₂ hmix hT1 (v T) (B T) (hdisj T) hg1
      (hsep T) hh_pos hφ_pos _ x y (cdf_nonneg _ _) (cdf_le_one _ _)).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp [M_β]; nlinarith) (by positivity)) (by positivity)
  nlinarith [show 0 ≤ 1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2 by positivity,
    sq_nonneg (h T)]

/-- Asymptotic second-moment bound for the normalized big-block sum `Λ_{t,T}` under canonical
Bernstein block sizes. -/
theorem eventually_integral_bigBlockSum_sq_le
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hb : IsRegularBandwidth h φ)
    (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ) (q : ℕ → ℕ) :
    ∃ C_big : ℝ, 0 < C_big ∧ ∀ᶠ T in atTop,
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S, ∀ y : ℝ,
        ∫ ω, (bigBlockSum K₁ K₂ (h T) (φ (h T)) (bernsteinBigBlockSize h φ q T)
          (bernsteinSmallBlockSize h φ q T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T t) x y (cdf (πStar T t x) y)) ^ 2 ∂(μ T) ≤
          C_big * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2) := by
  let r := bernsteinBigBlockSize h φ q; let s := bernsteinSmallBlockSize h φ q
  exact eventually_separated_block_family_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix
    (fun T ↦ T / (r T + s T)) (fun T ↦ bigBlockFinset T (r T) (s T))
    (fun T ↦ pairwiseDisjoint_bigBlockFinset T _ _ _)
    (Filter.Eventually.of_forall (one_le_bernsteinSmallBlockSize h φ q))
    (fun _ _ _ _ _ hne _ ha _ hb ↦ lag_gt_small_of_mem_bigBlockFinset_ne hne ha hb)
    (fun T t x y ω ↦ bigBlockSum K₁ K₂ (h T) (φ (h T)) (r T) (s T)
      (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x y (cdf (πStar T t x) y))
    (fun _ _ _ _ ↦ rfl)

/-- Asymptotic second-moment bound for the normalized small-block sum `Π_{t,T}` under canonical
Bernstein block sizes and blocking sequence `q`. -/
theorem eventually_integral_smallBlockSum_sq_le
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hb : IsRegularBandwidth h φ)
    (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ)
    {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) :
    ∃ C_small : ℝ, 0 < C_small ∧ ∀ᶠ T in atTop,
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S, ∀ y : ℝ,
        ∫ ω, (smallBlockSum K₁ K₂ (h T) (φ (h T)) (bernsteinBigBlockSize h φ q T)
          (bernsteinSmallBlockSize h φ q T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T t) x y (cdf (πStar T t x) y)) ^ 2 ∂(μ T) ≤
          C_small * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2) := by
  let r := bernsteinBigBlockSize h φ q; let s := bernsteinSmallBlockSize h φ q
  exact eventually_separated_block_family_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix
    (fun T ↦ T / (r T + s T)) (fun T ↦ smallBlockFinset T (r T) (s T))
    (fun T ↦ pairwiseDisjoint_smallBlockFinset T _ _ _)
    (eventually_one_le_bernsteinBigBlockSize hb hq)
    (fun _ _ _ _ _ hne _ ha _ hb ↦ lag_gt_big_of_mem_smallBlockFinset_ne hne ha hb)
    (fun T t x y ω ↦ smallBlockSum K₁ K₂ (h T) (φ (h T)) (r T) (s T)
      (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x y (cdf (πStar T t x) y))
    (fun _ _ _ _ ↦ rfl)

/-- Asymptotic second-moment bound for the normalized remainder-block sum `Ξ_{t,T}` under canonical
Bernstein block sizes. -/
theorem eventually_integral_remBlockSum_sq_le
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F) (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hb : IsRegularBandwidth h φ)
    (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ) (q : ℕ → ℕ) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ᶠ T in atTop,
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S, ∀ y : ℝ,
        ∫ ω, (remBlockSum K₁ K₂ (h T) (φ (h T)) (bernsteinBigBlockSize h φ q T)
          (bernsteinSmallBlockSize h φ q T) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T t) x y (cdf (πStar T t x) y)) ^ 2 ∂(μ T) ≤
          C_rem * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2) := by
  let r := bernsteinBigBlockSize h φ q; let s := bernsteinSmallBlockSize h φ q
  exact eventually_separated_block_family_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix
    (fun _ ↦ 1) (fun T _ ↦ remBlockFinset T (r T) (s T))
    (fun _ _ h₁ _ h₂ hne ↦ False.elim (by simp_all))
    (Filter.Eventually.of_forall fun _ : ℕ ↦ le_rfl)
    (fun _ _ h₁ _ h₂ hne ↦ False.elim (by simp_all))
    (fun T t x y ω ↦ remBlockSum K₁ K₂ (h T) (φ (h T)) (r T) (s T)
      (fun a ↦ X T a ω) (fun a ↦ Y T a ω) (rescaledTime T t) x y (cdf (πStar T t x) y))
    (fun _ _ _ _ ↦ funext fun _ ↦ by simp only [remBlockSum_def, Finset.sum_range_one])

end AsymptoticBlocks
end SecondMomentBounds

/-- Uniform second-moment bound for the centered empirical CDF numerator `nwZ` (`Z_{t,T}(y, x)`):
under local stationarity (`1 ≤ ρ`), Lipschitz conditional law, symmetric time kernel, Type-II
spatial kernel, small-ball condition, regular bandwidth, arithmetic $\beta$-mixing, and blocking
sequence `q`, `𝔼[Z_{t,T}(y, x) ^ 2] = O(1 / (T * h_T ^ 2 * φ(h_T) ^ 2) + h_T ^ 2)` uniformly over
`t` with `(t + 1) / T ∈ interiorTimeInterval C₁ (h T)`, `x ∈ S`, and `y ∈ ℝ`. -/
theorem eventually_integral_nwZ_sq_le
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {Y : ∀ T : ℕ, Fin T → Ω T → ℝ}
    {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} {L_F : ℝ}
    (hlaw : IsLipschitzCondLaw X Y μ πStar L_F)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ)
    {A γ p ζ : ℝ}
    (hmix : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, Y T a ω)) μ A γ p ζ)
    {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) :
    ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ᶠ T in atTop,
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval C₁ (h T) →
      ∀ x ∈ S, ∀ y : ℝ,
        ∫ ω, (nwZ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T t) x y (cdf (πStar T t x) y)) ^ 2 ∂(μ T) ≤
          C_Z * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2) := by
  obtain ⟨C₁_b, hC₁_pos, hbig⟩ :=
    eventually_integral_bigBlockSum_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix q
  obtain ⟨C₂_b, hC₂_pos, hsmall⟩ :=
    eventually_integral_smallBlockSum_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix hq
  obtain ⟨C₃_b, hC₃_pos, hrem⟩ :=
    eventually_integral_remBlockSum_sq_le hls hρ hlaw hK₁ hK₂ hsb hb hmix q
  refine ⟨3 * (C₁_b + C₂_b + C₃_b), by positivity, ?_⟩
  filter_upwards [hbig, hsmall, hrem] with T hT_big hT_small hT_rem t ht x hx y
  have hrs : 0 < bernsteinBigBlockSize h φ q T + bernsteinSmallBlockSize h φ q T :=
    Nat.add_pos_right _ (one_le_bernsteinSmallBlockSize h φ q T)
  have h3 := integral_nwZ_sq_le_three_mul (μ₀ := μ T) hK₂ K₁ (h T) (φ (h T)) hrs
    (hlaw.measurable_X T) (hlaw.measurable_Y T) (rescaledTime T t) x y (cdf (πStar T t x) y)
  linarith [hT_big t ht x hx y, hT_small t ht x hx y, hT_rem t ht x hx y]

/-- Additive-regression specialization of `eventually_integral_nwZ_sq_le`: transfers arithmetic
$\beta$-mixing from `(X, ε)` to `(X, Y)` along `Y_{a,T} = m^\star((a+1)/T, X_{a,T}) + ε_{a,T}`. -/
theorem eventually_integral_nwZ_sq_le_of_additive
    {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {Y ε : ∀ T : ℕ, Fin T → Ω T → ℝ} {mStar : ℝ → ℋ → ℝ}
    {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    (hreg : ∀ T : ℕ, IsAdditiveRegression (X T) (Y T) (ε T) mStar (μ T))
    {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} {L_F : ℝ} (hlaw : IsLipschitzCondLaw X Y μ πStar L_F)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ) {A γ p ζ : ℝ}
    (hmix_err : IsArithmeticBetaMixing (fun T a ω ↦ (X T a ω, ε T a ω)) μ A γ p ζ)
    {q : ℕ → ℕ} (hq : IsBlockingSeq h φ q) :
    ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ᶠ T in atTop,
      ∀ t : Fin T, rescaledTime T t ∈ interiorTimeInterval C₁ (h T) → ∀ x ∈ S, ∀ y : ℝ,
        ∫ ω, (nwZ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) (fun a ↦ Y T a ω)
          (rescaledTime T t) x y (cdf (πStar T t x) y)) ^ 2 ∂(μ T) ≤
          C_Z * (1 / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) + (h T) ^ 2) := by
  let Y' : ∀ T : ℕ, Fin T → Ω T → ℝ := fun T a ω ↦ mStar (rescaledTime T a) (X T a ω) + ε T a ω
  have hmix_Y' := hmix_err.pair_add_of_pair (fun T a ↦ (hreg T).measurable_mStar_comp a)
  have hlaw_Y' : IsLipschitzCondLaw X Y' μ πStar L_F := {
    measurable_X := hlaw.measurable_X
    measurable_Y := fun T a ↦ measurable_snd.comp (hmix_Y'.measurable_W T a)
    isMarkov := hlaw.isMarkov
    cond_law := fun T a {Aset Bset} hA hB ↦ by
      have hae : (X T a ⁻¹' Aset ∩ Y' T a ⁻¹' Bset : Set (Ω T)) =ᵐ[μ T]
          (X T a ⁻¹' Aset ∩ Y T a ⁻¹' Bset) := by
        filter_upwards [(hreg T).eq_add a] with ω hω
        change (X T a ω ∈ Aset ∧ Y' T a ω ∈ Bset) ↔ (X T a ω ∈ Aset ∧ Y T a ω ∈ Bset)
        dsimp only [Y']; rw [← hω]
      rw [measure_congr hae, hlaw.cond_law T a hA hB]
    L_F_nonneg := hlaw.L_F_nonneg
    cdf_lipschitz := hlaw.cdf_lipschitz }
  obtain ⟨C_Z, hC_pos, hev⟩ :=
    eventually_integral_nwZ_sq_le hls hρ hlaw_Y' hK₁ hK₂ hsb hb hmix_Y' hq
  refine ⟨C_Z, hC_pos, ?_⟩; filter_upwards [hev] with T hT t ht x hx y
  rw [integral_congr_ae (g := fun ω ↦ (nwZ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω)
      (fun a ↦ Y' T a ω) (rescaledTime T t) x y (cdf (πStar T t x) y)) ^ 2)
    ((ae_all_iff.mpr fun a ↦ (hreg T).eq_add a).mono fun ω hω ↦ by dsimp only; rw [funext hω])]
  exact hT t ht x hx y

end Papers.arxiv_2504_06453
end
