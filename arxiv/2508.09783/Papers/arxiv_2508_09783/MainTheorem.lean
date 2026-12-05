module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Perfect message
   authentication codes are robust to small deviations from uniform key distributions",
   arXiv:2508.09783, https://arxiv.org/abs/2508.09783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MAC.PolynomialEvaluation
public import Papers.arxiv_2508_09783.StatisticalDistance
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Robustness of Perfect MACs to Non-Uniform Key Distributions (Theorem 1)

This module formalizes the security bounds from Sections 2.3 and 4 of Boris Ryabko, *Perfect
message authentication codes are robust to small deviations from uniform key distributions*
(`arXiv:2508.09783`):

- Almost-Δ-universality of `polyHash` via
  `Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_of_polynomial`.
- Consistent key-pair cardinality `|Z_{a, t₀}| = |F|` (proof of Theorem 1).
- **Theorem 1** (`\label{th}`, equations `\label{eps2}` and `\label{eps3}`) over arbitrary finite
  fields `F` and specialized to `ZMod p` for prime `p`, for both variable-length messages (`ν ≤ l`,
  equation `\label{fg}`) and fixed-length messages `Fin l → ZMod p` (where `\label{mac}` and
  `\label{fg}` coincide).
- Scaled-deviation corollary (`δᵢ = μᵢ / |Z_p|`) and uniform-key recovery (equation `\label{eps}`).
- Concrete non-vacuity witness on `ZMod 11`, `l = 2` with strictly sub-unit security bound.
- Compiling counterexample showing why the literal fixed top exponent `k₁^(l+1)` in equation
  `\label{mac}` (`main.tex:157`) fails for variable-length messages (`ν ≤ l`), unlike `k₁^(ν+1)` in
  equation `\label{fg}` (`main.tex:298`).

## Main results

- `Papers.arxiv_2508_09783.theorem1_field_bound_pMax`: Theorem 1 over any
  finite field `F`.
- `Papers.arxiv_2508_09783.theorem1_eq_eps2`: Theorem 1 over `ZMod p`.
- `Papers.arxiv_2508_09783.theorem1_eq_eps3`: Theorem 1 over `ZMod p`.
- `Papers.arxiv_2508_09783.corollary_scaled_deviation`: post-Theorem-1 bound for
  `δᵢ = μᵢ / |Z_p|`.
- `Papers.arxiv_2508_09783.uniform_perfectMAC_advantage_le`: uniform-key bound.
- `Papers.arxiv_2508_09783.theorem1_nonvacuity_witness`: non-degenerate intended-domain witness.
- `Papers.arxiv_2508_09783.counterexample_fixedTopExp_variableLength`: compiling counterexample
  for `\label{mac}` on variable-length messages.
-/

public section

namespace Papers.arxiv_2508_09783

open Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal

/-! ### Auxiliary lemmas: key-pair set size and Δ-universality -/

/-- For any message `a` and tag `t₀`, the set `Z_{a, t₀} = {(k₁, k₂) | g(a, k₁, k₂) = t₀}` of
key pairs consistent with `(a, t₀)` has cardinality `|F|` (Section 4, proof of Theorem 1). -/
theorem card_consistentKeys_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {l : ℕ}
    (a : Message F l) (t₀ : F) :
    (Finset.univ.filter fun k : F × F => polySign k a = t₀).card = Fintype.card F := by
  have hset :
      Finset.univ.filter (fun k : F × F => polySign k a = t₀) =
        Finset.univ.image (fun k₁ : F => (k₁, t₀ - polyHash a k₁)) := by
    ext ⟨k₁, k₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      exists_eq_left]
    rw [polySign_eq_iff_snd]
    exact eq_comm
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]

/-- The bound `|Z_{a, t₀}| ≤ |F|` stated in Section 4 (proof of Theorem 1). -/
theorem card_consistentKeys_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {l : ℕ}
    (a : Message F l) (t₀ : F) :
    (Finset.univ.filter fun k : F × F => polySign k a = t₀).card ≤ Fintype.card F :=
  le_of_eq (card_consistentKeys_eq a t₀)

/-- The polynomial hash family `polyHash` of equation `\label{fg}` is `(l + 1) / |F|`-almost
Δ-universal under a uniform key `k₁`, reusing
`Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_of_polynomial`. -/
theorem isDeltaUniversalHash_polyHash {F : Type*} [Field F] [Fintype F] (l : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k₁ (m : Message F l) => polyHash m k₁)
      ((l + 1 : ℕ) / (Fintype.card F : ℝ≥0∞)) := by
  have hfun :
      (fun k₁ (m : Message F l) => polyHash m k₁) =
        (fun k₁ (m : Message F l) => (msgPoly m.blocks).eval k₁) := by
    funext k₁ m
    exact polyHash_eq_eval_msgPoly m k₁
  rw [hfun]
  exact Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_of_polynomial
    (fun m : Message F l => msgPoly m.blocks)
    (fun _ _ h => Message.ext (msgPoly_injective h))
    (fun m => coeff_zero_msgPoly m.blocks)
    (fun m => natDegree_msgPoly_le m)

/-- Uniform-key one-time Carter–Wegman forgery bound for `polyHash` via upstream
`Cslib.Crypto.Protocols.CarterWegman.oneTimeGame_le`. -/
theorem carterWegman_polyHash_oneTimeGame_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (l : ℕ)
    (forger : Cslib.Crypto.Protocols.CarterWegman.OneTimeForger (Message F l) F) :
    Cslib.Crypto.Protocols.CarterWegman.oneTimeGame
      (PMF.uniformOfFintype F) (fun k₁ m => polyHash m k₁) forger true ≤
      ((l + 1 : ℕ) / (Fintype.card F : ℝ≥0∞)) :=
  Cslib.Crypto.Protocols.CarterWegman.oneTimeGame_le (isDeltaUniversalHash_polyHash l) forger

/-! ### Core Proof of Theorem 1 over an Arbitrary Finite Field -/

/-- Helper: averaging a nonnegative function bounded by `c` against a `PMF` is bounded by `c`. -/
private theorem tsum_pmf_mul_le {α : Type*} (μ : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ x, f x ≤ c) :
    ∑' x, μ x * f x ≤ c :=
  calc ∑' x, μ x * f x
      ≤ ∑' x, μ x * c := by
        refine tsum_le_tsum fun x => ?_
        gcongr
        exact hf x
    _ = (∑' x, μ x) * c := ENNReal.tsum_mul_right
    _ = c := by rw [μ.tsum_coe, one_mul]

/-- Helper: commuting a finite sum with an unconditional `tsum` in `ℝ≥0∞`. -/
private theorem sum_tsum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' a : α, f i a = ∑' a : α, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← tsum_add]
    refine tsum_congr fun a => ?_
    rw [Finset.sum_insert hi]

/-- Core per-query bound for Theorem 1: for a fixed queried message `a`, adversary state `st`,
and observed tag `t₀`, the joint winning probability summed over `k₁ ∈ F` is at most
`P_max^{l+1}(δ₁) · P_max^1(δ₂)`. -/
private theorem inner_tag_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (P₁ P₂ : PMF F) {δ₁ δ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype F) = δ₁)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype F) = δ₂)
    (a : Message F l) (t₀ : F) (μ : PMF (Message F l × F)) :
    ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
        (μ.bind fun p =>
          PMF.pure (decide (p.1 ≠ a) && decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀)))
          true ≤
      ENNReal.ofReal (maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂) := by
  have hrange₂ := exists_statDist_uniform_eq_iff.mp ⟨P₂, hδ₂⟩
  have hM₂_nonneg : 0 ≤ maxSubsetProb F 1 δ₂ :=
    maxSubsetProb_nonneg le_rfl hrange₂.1 hrange₂.2
  have hrewrite :
      ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
          (μ.bind fun p =>
            PMF.pure (decide (p.1 ≠ a) && decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀)))
            true =
        ∑' p : Message F l × F, μ p *
          ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
            PMF.pure (decide (p.1 ≠ a) && decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀))
              true := by
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    rw [sum_tsum_ennreal]
    refine tsum_congr fun p => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    ring
  rw [hrewrite]
  refine tsum_pmf_mul_le μ fun ⟨b, t₁⟩ => ?_
  by_cases hba : b = a
  · subst hba
    simp [PMF.pure_apply]
  · let R : Finset F :=
      Finset.univ.filter fun k₁ : F => polyHash b k₁ - polyHash a k₁ = t₁ - t₀
    have hRcard : R.card ≤ l + 1 := card_polyHash_diff_eq_le hba (t₁ - t₀)
    have hsum_eq :
        ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
            PMF.pure (decide (b ≠ a) && decide (polyHash b k₁ - polyHash a k₁ = t₁ - t₀)) true =
          ∑ k₁ ∈ R, P₁ k₁ * P₂ (t₀ - polyHash a k₁) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk : polyHash b k₁ - polyHash a k₁ = t₁ - t₀
      · simp [PMF.pure_apply, hba, hk]
      · simp [PMF.pure_apply, hba, hk]
    rw [hsum_eq]
    have htoReal_sum :
        ∑ k₁ ∈ R, P₁ k₁ * P₂ (t₀ - polyHash a k₁) =
          ENNReal.ofReal (∑ k₁ ∈ R, (P₁ k₁).toReal * (P₂ (t₀ - polyHash a k₁)).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (P₁.apply_ne_top _),
        ENNReal.ofReal_toReal (P₂.apply_ne_top _)]
    rw [htoReal_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ k₁ ∈ R, (P₁ k₁).toReal * (P₂ (t₀ - polyHash a k₁)).toReal
        ≤ ∑ k₁ ∈ R, (P₁ k₁).toReal * maxSubsetProb F 1 δ₂ :=
          Finset.sum_le_sum fun k₁ _ =>
            mul_le_mul_of_nonneg_left (apply_le_maxSubsetProb_one P₂ _ hδ₂)
              ENNReal.toReal_nonneg
      _ = (∑ k₁ ∈ R, (P₁ k₁).toReal) * maxSubsetProb F 1 δ₂ := (Finset.sum_mul ..).symm
      _ ≤ maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂ :=
          mul_le_mul_of_nonneg_right
            (sum_subset_le_maxSubsetProb P₁ (by omega) hRcard hδ₁) hM₂_nonneg

/-- **Theorem 1** (`\label{th}`, equation `\label{eps2}`), generalized to any finite field `F`:
for independent key distributions `P₁, P₂` on `F` with `Δ(P₁, U) = δ₁` and `Δ(P₂, U) = δ₂`,
every stateful randomized one-time adversary `A` has advantage at most
`|F| · P_max^{l+1}(δ₁) · P_max^1(δ₂)`. -/
theorem theorem1_field_bound_pMax {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l : ℕ} {σ : Type*}
    (P₁ P₂ : PMF F) {δ₁ δ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype F) = δ₁)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype F) = δ₂)
    (A : OneTimeAdversary (Message F l) F σ) :
    advantage (perfectMAC F l) (indepKeyDist P₁ P₂) A ≤
      (Fintype.card F : ℝ) * maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂ := by
  have hrange₁ := exists_statDist_uniform_eq_iff.mp ⟨P₁, hδ₁⟩
  have hrange₂ := exists_statDist_uniform_eq_iff.mp ⟨P₂, hδ₂⟩
  have hM₁_nonneg : 0 ≤ maxSubsetProb F (l + 1) δ₁ :=
    maxSubsetProb_nonneg (by omega) hrange₁.1 hrange₁.2
  have hM₂_nonneg : 0 ≤ maxSubsetProb F 1 δ₂ :=
    maxSubsetProb_nonneg le_rfl hrange₂.1 hrange₂.2
  have hB_nonneg :
      0 ≤ (Fintype.card F : ℝ) * maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂ := by
    positivity
  refine advantage_le_of_le_ofReal _ _ _ hB_nonneg ?_
  -- Step 1: swap `A.choose` outside `indepKeyDist P₁ P₂` and fix `(a, st)`.
  rw [attackGame_perfectMAC_eq_comm, PMF.bind_apply]
  refine tsum_pmf_mul_le A.choose fun ⟨a, st⟩ => ?_
  -- Step 2: expand the product key distribution and reindex `k₂ = t₀ - f(a, k₁)`.
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  have hreindex :
      ∑ k₁ : F, ∑ k₂ : F,
          indepKeyDist P₁ P₂ (k₁, k₂) *
            ((A.guess st (polySign (k₁, k₂) a)).bind fun p =>
              PMF.pure (decide (p.1 ≠ a) && decide (polySign (k₁, k₂) p.1 = p.2))) true =
        ∑ t₀ : F, ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
            ((A.guess st t₀).bind fun p =>
              PMF.pure (decide (p.1 ≠ a) &&
                decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀))) true := by
    calc ∑ k₁ : F, ∑ k₂ : F,
            indepKeyDist P₁ P₂ (k₁, k₂) *
              ((A.guess st (polySign (k₁, k₂) a)).bind fun p =>
                PMF.pure (decide (p.1 ≠ a) && decide (polySign (k₁, k₂) p.1 = p.2))) true
        = ∑ k₁ : F, ∑ t₀ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
            ((A.guess st t₀).bind fun p =>
              PMF.pure (decide (p.1 ≠ a) &&
                decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀))) true := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (polyHash a k₁))]
          refine Finset.sum_congr rfl fun t₀ _ => ?_
          simp only [Equiv.subRight_apply, indepKeyDist_apply]
          rw [polySign_sub_hash]
          have hbind :
              ((A.guess st t₀).bind fun p =>
                  PMF.pure (decide (p.1 ≠ a) &&
                    decide (polySign (k₁, t₀ - polyHash a k₁) p.1 = p.2))) =
                ((A.guess st t₀).bind fun p =>
                  PMF.pure (decide (p.1 ≠ a) &&
                    decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀))) := by
            congr 1; funext p
            simp [polySign_shift_eq_iff]
          rw [hbind]
      _ = ∑ t₀ : F, ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
            ((A.guess st t₀).bind fun p =>
              PMF.pure (decide (p.1 ≠ a) &&
                decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀))) true :=
          Finset.sum_comm
  rw [hreindex]
  -- Step 3: bound each `t₀` term and sum over `|F|` tags.
  calc ∑ t₀ : F, ∑ k₁ : F, P₁ k₁ * P₂ (t₀ - polyHash a k₁) *
          ((A.guess st t₀).bind fun p =>
            PMF.pure (decide (p.1 ≠ a) &&
              decide (polyHash p.1 k₁ - polyHash a k₁ = p.2 - t₀))) true
      ≤ ∑ _t₀ : F, ENNReal.ofReal (maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂) :=
        Finset.sum_le_sum fun t₀ _ => inner_tag_bound P₁ P₂ hδ₁ hδ₂ a t₀ (A.guess st t₀)
    _ = (Fintype.card F : ℝ≥0∞) *
          ENNReal.ofReal (maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal
          ((Fintype.card F : ℝ) * maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂) := by
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Explicit-product form of Theorem 1 over any finite field `F`, holding
unconditionally (even without the side conditions `(l + 1) ≤ |F|(1 - δ₁)` and
`1 ≤ |F|(1 - δ₂)`). -/
theorem theorem1_field_bound_explicit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l : ℕ} {σ : Type*}
    (P₁ P₂ : PMF F) {δ₁ δ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype F) = δ₁)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype F) = δ₂)
    (A : OneTimeAdversary (Message F l) F σ) :
    advantage (perfectMAC F l) (indepKeyDist P₁ P₂) A ≤
      (Fintype.card F : ℝ) *
        (δ₁ + ((l + 1 : ℕ) : ℝ) / Fintype.card F) *
        (δ₂ + 1 / (Fintype.card F : ℝ)) := by
  have hrange₁ := exists_statDist_uniform_eq_iff.mp ⟨P₁, hδ₁⟩
  have hrange₂ := exists_statDist_uniform_eq_iff.mp ⟨P₂, hδ₂⟩
  have hδ₁_nonneg : 0 ≤ δ₁ := hrange₁.1
  have h1 : maxSubsetProb F (l + 1) δ₁ ≤ δ₁ + ((l + 1 : ℕ) : ℝ) / Fintype.card F :=
    maxSubsetProb_le_add_div (by omega) hrange₁.1 hrange₁.2
  have h2 : maxSubsetProb F 1 δ₂ ≤ δ₂ + 1 / (Fintype.card F : ℝ) := by
    simpa using maxSubsetProb_le_add_div (α := F) (s := 1) le_rfl hrange₂.1 hrange₂.2
  have hM₂_nonneg : 0 ≤ maxSubsetProb F 1 δ₂ :=
    maxSubsetProb_nonneg le_rfl hrange₂.1 hrange₂.2
  calc advantage (perfectMAC F l) (indepKeyDist P₁ P₂) A
      ≤ (Fintype.card F : ℝ) * maxSubsetProb F (l + 1) δ₁ * maxSubsetProb F 1 δ₂ :=
        theorem1_field_bound_pMax P₁ P₂ hδ₁ hδ₂ A
    _ ≤ (Fintype.card F : ℝ) *
          (δ₁ + ((l + 1 : ℕ) : ℝ) / Fintype.card F) *
          (δ₂ + 1 / (Fintype.card F : ℝ)) := by
        have hmul1 :
            (Fintype.card F : ℝ) * maxSubsetProb F (l + 1) δ₁ ≤
              (Fintype.card F : ℝ) * (δ₁ + ((l + 1 : ℕ) : ℝ) / Fintype.card F) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        exact mul_le_mul hmul1 h2 hM₂_nonneg (by positivity)

/-! ### Theorem 1 over `ZMod p` and Corollaries -/

/-- **Theorem 1** (`\label{th}`, equation `\label{eps2}`): for prime `p`, maximal message length
`l`, and independent key distributions `P₁, P₂` on `ZMod p` with `Δ(P₁, U) = δ₁` and
`Δ(P₂, U) = δ₂`, every one-time adversary `A` against `perfectMACMod p l` satisfies
`Adv[A, P] ≤ |Z_p| · P_max^{l+1}(δ₁) · P_max^1(δ₂)`. -/
theorem theorem1_eq_eps2 {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Type*}
    (P₁ P₂ : PMF (ZMod p)) {δ₁ δ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype (ZMod p)) = δ₁)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype (ZMod p)) = δ₂)
    (A : OneTimeAdversary (Message (ZMod p) l) (ZMod p) σ) :
    advantage (perfectMACMod p l) (indepKeyDist P₁ P₂) A ≤
      (p : ℝ) * maxSubsetProb (ZMod p) (l + 1) δ₁ * maxSubsetProb (ZMod p) 1 δ₂ := by
  rw [advantage_perfectMACMod_eq]
  simpa [ZMod.card] using theorem1_field_bound_pMax P₁ P₂ hδ₁ hδ₂ A

/-- **Theorem 1** (`\label{th}`, equation `\label{eps3}`): under `(l + 1) ≤ p · (1 - δ₁)` and
`1 ≤ p · (1 - δ₂)` (matching the paper's statement; note the bound also holds unconditionally via
`theorem1_field_bound_explicit`),
`Adv[A, P] ≤ |Z_p| · (δ₁ + (l + 1)/|Z_p|) · (δ₂ + 1/|Z_p|)`. -/
theorem theorem1_eq_eps3 {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Type*}
    (P₁ P₂ : PMF (ZMod p)) {δ₁ δ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype (ZMod p)) = δ₁)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype (ZMod p)) = δ₂)
    (hcond₁ : ((l + 1 : ℕ) : ℝ) ≤ (p : ℝ) * (1 - δ₁))
    (hcond₂ : (1 : ℝ) ≤ (p : ℝ) * (1 - δ₂))
    (A : OneTimeAdversary (Message (ZMod p) l) (ZMod p) σ) :
    advantage (perfectMACMod p l) (indepKeyDist P₁ P₂) A ≤
      (p : ℝ) * (δ₁ + ((l + 1 : ℕ) : ℝ) / p) * (δ₂ + 1 / (p : ℝ)) := by
  have hrange₁ := exists_statDist_uniform_eq_iff.mp ⟨P₁, hδ₁⟩
  have hrange₂ := exists_statDist_uniform_eq_iff.mp ⟨P₂, hδ₂⟩
  have h1 : maxSubsetProb (ZMod p) (l + 1) δ₁ = δ₁ + ((l + 1 : ℕ) : ℝ) / p := by
    rw [lemma1_maxSubsetProb (by omega) hrange₁.1 hrange₁.2, ZMod.card]
    simp only [hcond₁, ↓reduceIte]
  have h2 : maxSubsetProb (ZMod p) 1 δ₂ = δ₂ + 1 / (p : ℝ) := by
    rw [lemma1_maxSubsetProb le_rfl hrange₂.1 hrange₂.2, ZMod.card, Nat.cast_one]
    simp only [hcond₂, ↓reduceIte]
  have hmain := theorem1_eq_eps2 P₁ P₂ hδ₁ hδ₂ A
  rwa [h1, h2] at hmain

/-- Fixed-length specialization of Theorem 1 on `M = Fin l → ZMod p`, where
equations `\label{mac}` and `\label{fg}` coincide identically. -/
theorem theorem1_fixedLength_eq_eps2 {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Type*}
    (P₁ P₂ : PMF (ZMod p)) {δ₁ δ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype (ZMod p)) = δ₁)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype (ZMod p)) = δ₂)
    (A : OneTimeAdversary (Fin l → ZMod p) (ZMod p) σ) :
    advantage (fixedLengthMAC (ZMod p) l) (indepKeyDist P₁ P₂) A ≤
      (p : ℝ) * maxSubsetProb (ZMod p) (l + 1) δ₁ * maxSubsetProb (ZMod p) 1 δ₂ := by
  rw [advantage_fixedLengthMAC_eq, ← advantage_perfectMACMod_eq]
  exact theorem1_eq_eps2 P₁ P₂ hδ₁ hδ₂ _

/-- Post-Theorem-1 scaled-deviation bound (Section 4, lines 406–410): when
`δ₁ = μ₁ / |Z_p|` and `δ₂ = μ₂ / |Z_p|`,
`Adv[A, P] ≤ (μ₁ + l + 1)(μ₂ + 1) / |Z_p|`. -/
theorem corollary_scaled_deviation {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Type*}
    (P₁ P₂ : PMF (ZMod p)) {μ₁ μ₂ : ℝ}
    (hδ₁ : statDist P₁ (PMF.uniformOfFintype (ZMod p)) = μ₁ / p)
    (hδ₂ : statDist P₂ (PMF.uniformOfFintype (ZMod p)) = μ₂ / p)
    (A : OneTimeAdversary (Message (ZMod p) l) (ZMod p) σ) :
    advantage (perfectMACMod p l) (indepKeyDist P₁ P₂) A ≤
      (μ₁ + ((l + 1 : ℕ) : ℝ)) * (μ₂ + 1) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [advantage_perfectMACMod_eq]
  have h := theorem1_field_bound_explicit P₁ P₂ hδ₁ hδ₂ A
  simp only [ZMod.card] at h
  have hrhs :
      (p : ℝ) * (μ₁ / p + ((l + 1 : ℕ) : ℝ) / p) * (μ₂ / p + 1 / (p : ℝ)) =
        (μ₁ + ((l + 1 : ℕ) : ℝ)) * (μ₂ + 1) / (p : ℝ) := by
    field_simp
  rwa [hrhs] at h

/-- Uniform-key security of the perfect MAC `P` (Section 2.3, equation `\label{eps}`, and
Section 4, lines 411–412): when `(k₁, k₂)` is uniformly distributed on `Z_p²`,
`Adv[A, P] ≤ (l + 1) / |Z_p|` for all adversaries `A`. -/
theorem uniform_perfectMAC_advantage_le {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Type*}
    (A : OneTimeAdversary (Message (ZMod p) l) (ZMod p) σ) :
    advantage (perfectMACMod p l) (PMF.uniformOfFintype (ZMod p × ZMod p)) A ≤
      ((l + 1 : ℕ) : ℝ) / (p : ℝ) := by
  rw [← indepKeyDist_uniformOfFintype]
  have h0 : statDist (PMF.uniformOfFintype (ZMod p)) (PMF.uniformOfFintype (ZMod p)) =
      (0 : ℝ) / p := by
    rw [statDist_self, zero_div]
  have h := corollary_scaled_deviation (p := p) (l := l)
    (PMF.uniformOfFintype (ZMod p)) (PMF.uniformOfFintype (ZMod p)) h0 h0 A
  simpa using h

/-! ### Non-Vacuity Witness and Equation `\label{mac}` Variable-Length Counterexample -/

/-- Auxiliary shifted-mass distribution on `ZMod 11`: assigns probability `2 / 11` to `0`,
`0` to `1`, and `1 / 11` to all other elements, giving statistical distance `1 / 11` from
uniform. -/
private noncomputable def witnessPMF11 : PMF (ZMod 11) := by
  let f : ZMod 11 → ℝ≥0∞ := fun x =>
    if x = 0 then (2 : ℝ≥0∞) / 11
    else if x = 1 then 0
    else (1 : ℝ≥0∞) / 11
  refine ⟨f, ?_⟩
  have hsum : ∑ x : ZMod 11, f x = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 11))]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : ZMod 11)⟩)]
    have hf0 : f 0 = (2 : ℝ≥0∞) / 11 := by simp [f]
    have hf1 : f 1 = 0 := by
      have hne : (1 : ZMod 11) ≠ 0 := by decide
      simp [f, hne]
    have hrest :
        ∑ x ∈ (Finset.univ.erase (0 : ZMod 11)).erase 1, f x = 9 * ((1 : ℝ≥0∞) / 11) := by
      have hconst :
          ∀ x ∈ (Finset.univ.erase (0 : ZMod 11)).erase 1, f x = (1 : ℝ≥0∞) / 11 := by
        intro x hx
        have h1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        have h0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [f, h0, h1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase (0 : ZMod 11)).erase 1).card = 9 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [hcard]
      norm_num
    rw [hf0, hf1, hrest, zero_add, mul_div_assoc', mul_one, ← ENNReal.add_div]
    have h11 : (2 : ℝ≥0∞) + 9 = 11 := by norm_num
    rw [h11, ENNReal.div_self (by norm_num) (by norm_num)]
  exact hsum ▸ hasSum_fintype _

private theorem statDist_witnessPMF11 :
    statDist witnessPMF11 (PMF.uniformOfFintype (ZMod 11)) = 1 / 11 := by
  rw [statDist_eq]
  have hterm :
      ∀ x : ZMod 11,
        |(witnessPMF11 x).toReal - ((PMF.uniformOfFintype (ZMod 11)) x).toReal| =
          if x = 0 then (1 : ℝ) / 11 else if x = 1 then (1 : ℝ) / 11 else 0 := by
    intro x
    have hu : ((PMF.uniformOfFintype (ZMod 11)) x).toReal = 1 / 11 := by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv]
      norm_num
    rw [hu]
    change |(if x = 0 then (2 : ℝ≥0∞) / 11 else if x = 1 then 0 else (1 : ℝ≥0∞) / 11).toReal -
      1 / 11| = _
    split_ifs
    · rw [ENNReal.toReal_div]; norm_num
    · norm_num
    · rw [ENNReal.toReal_div]; norm_num
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 11))]
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : ZMod 11)⟩)]
  have hne : (1 : ZMod 11) ≠ 0 := by decide
  have hrest :
      ∑ x ∈ (Finset.univ.erase (0 : ZMod 11)).erase 1,
        (if x = 0 then (1 : ℝ) / 11 else if x = 1 then (1 : ℝ) / 11 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have h0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [h0, h1]
  rw [hrest]
  simp only [↓reduceIte, hne, add_zero]
  norm_num

/-- **Joint non-vacuity witness for Theorem 1**:
on the non-degenerate intended domain `ZMod 11` (`p = 11` prime, `l = 2`), there exist non-uniform
independent key distributions `P₁, P₂` with `δ₁ = δ₂ = 1 / 11 > 0` satisfying both side conditions
`(l + 1) ≤ 11 · (1 - δ₁)` and `1 ≤ 11 · (1 - δ₂)`, and a concrete adversary `A` with strictly
positive advantage bounded by Theorem 1's sub-unit bound `8 / 11 < 1`. -/
theorem theorem1_nonvacuity_witness :
    ∃ (P₁ P₂ : PMF (ZMod 11)) (δ₁ δ₂ : ℝ)
      (A : OneTimeAdversary (Message (ZMod 11) 2) (ZMod 11) Unit),
      statDist P₁ (PMF.uniformOfFintype (ZMod 11)) = δ₁ ∧
      statDist P₂ (PMF.uniformOfFintype (ZMod 11)) = δ₂ ∧
      0 < δ₁ ∧ 0 < δ₂ ∧
      ((2 + 1 : ℕ) : ℝ) ≤ (11 : ℝ) * (1 - δ₁) ∧
      (1 : ℝ) ≤ (11 : ℝ) * (1 - δ₂) ∧
      0 < advantage (perfectMACMod 11 2) (indepKeyDist P₁ P₂) A ∧
      advantage (perfectMACMod 11 2) (indepKeyDist P₁ P₂) A ≤
        (11 : ℝ) * (δ₁ + ((2 + 1 : ℕ) : ℝ) / 11) * (δ₂ + 1 / (11 : ℝ)) ∧
      (11 : ℝ) * (δ₁ + ((2 + 1 : ℕ) : ℝ) / 11) * (δ₂ + 1 / (11 : ℝ)) < 1 := by
  have h21 : (2 : ZMod 11) ≠ 1 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let a : Message (ZMod 11) 2 := ⟨[1], by simp⟩
  let b : Message (ZMod 11) 2 := ⟨[2], by simp⟩
  have hba : b ≠ a := by
    intro h
    have hblocks := congrArg Message.blocks h
    simp only [a, b, List.cons.injEq, and_true] at hblocks
    exact h21 hblocks
  let A : OneTimeAdversary (Message (ZMod 11) 2) (ZMod 11) Unit :=
    { choose := PMF.pure (a, ())
      guess := fun _ t₀ => PMF.pure (b, t₀) }
  have hadv_bound := theorem1_eq_eps3 witnessPMF11 witnessPMF11
    statDist_witnessPMF11 statDist_witnessPMF11 (by norm_num) (by norm_num) A
  have hadv_pos :
      0 < advantage (perfectMACMod 11 2) (indepKeyDist witnessPMF11 witnessPMF11) A := by
    have hsign : polySign ((0 : ZMod 11), (0 : ZMod 11)) b =
        polySign ((0 : ZMod 11), (0 : ZMod 11)) a := by
      rw [polySign_zero_key, polySign_zero_key]
    have hwin := single_key_le_attackGame_perfectMACMod_replay
      (indepKeyDist witnessPMF11 witnessPMF11) a b (0, 0) hba hsign
    have hk_val : indepKeyDist witnessPMF11 witnessPMF11 (0, 0) =
        (2 : ℝ≥0∞) / 11 * ((2 : ℝ≥0∞) / 11) := by
      have hw0 : witnessPMF11 0 = (2 : ℝ≥0∞) / 11 := by
        change (if (0 : ZMod 11) = 0 then (2 : ℝ≥0∞) / 11 else
          if (0 : ZMod 11) = 1 then 0 else (1 : ℝ≥0∞) / 11) = _
        simp
      rw [indepKeyDist_apply, hw0]
    rw [hk_val] at hwin
    have hlt : (0 : ℝ) < ((2 : ℝ≥0∞) / 11 * ((2 : ℝ≥0∞) / 11)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_div]
      norm_num
    exact advantage_pos_of_le _ _ _ hlt hwin
  refine ⟨witnessPMF11, witnessPMF11, 1 / 11, 1 / 11, A,
    statDist_witnessPMF11, statDist_witnessPMF11, by norm_num, by norm_num,
    by norm_num, by norm_num, hadv_pos, hadv_bound, by norm_num⟩

/-- **Compiling counterexample for literal equation `\label{mac}` on variable-length messages**
(`main.tex:157` vs `main.tex:298`): over `ZMod 5` (`p = 5` prime) with maximal message length
`l = 2` and uniform independent keys (`δ₁ = δ₂ = 0`), the literal fixed-top-exponent signing map
`fixedTopPolySign` (`k₁^(l+1) + a₁ k₁^ν + … + a_ν k₁ + k₂`) assigns identical tags to the distinct
positive-length messages `a = (0)` (`ν = 1`) and `b = (0, 0)` (`ν = 2`) for every key `(k₁, k₂)`.
Consequently, an explicit adversary achieves advantage `1 > 3 / 5 = (l + 1) / |Z_p|`, falsifying
both equation `\label{eps}` and Theorem 1 unless `k₁^(l+1)` is replaced by `k₁^(ν+1)` as in
equation `\label{fg}` (or messages are restricted to fixed length `ν = l`). -/
theorem counterexample_fixedTopExp_variableLength :
    ∃ A : OneTimeAdversary (Message (ZMod 5) 2) (ZMod 5) Unit,
      advantage (fixedTopMAC (ZMod 5) 2)
        (indepKeyDist (PMF.uniformOfFintype (ZMod 5)) (PMF.uniformOfFintype (ZMod 5))) A = 1 ∧
      ((2 + 1 : ℕ) : ℝ) / (5 : ℝ) <
        advantage (fixedTopMAC (ZMod 5) 2)
          (indepKeyDist (PMF.uniformOfFintype (ZMod 5)) (PMF.uniformOfFintype (ZMod 5))) A := by
  let a : Message (ZMod 5) 2 := ⟨[0], by decide⟩
  let b : Message (ZMod 5) 2 := ⟨[0, 0], by decide⟩
  have hba : b ≠ a := by decide
  let A : OneTimeAdversary (Message (ZMod 5) 2) (ZMod 5) Unit :=
    { choose := PMF.pure (a, ())
      guess := fun _ t₀ => PMF.pure (b, t₀) }
  have hcoll : ∀ k : ZMod 5 × ZMod 5, fixedTopPolySign k b = fixedTopPolySign k a := by
    intro k
    have ha0 : ∀ i : Fin a.blocks.length, a.blocks[i] = 0 := by
      intro i; fin_cases i; rfl
    have hb0 : ∀ i : Fin b.blocks.length, b.blocks[i] = 0 := by
      intro i; fin_cases i <;> rfl
    rw [fixedTopPolySign_of_all_zero k b hb0, fixedTopPolySign_of_all_zero k a ha0]
  have hgame := attackGame_fixedTopMAC_replay_eq_pure_true
    (indepKeyDist (PMF.uniformOfFintype (ZMod 5)) (PMF.uniformOfFintype (ZMod 5))) a b hba hcoll
  have hadv := advantage_eq_one_of_attackGame_eq_pure_true _ _ _ hgame
  refine ⟨A, hadv, ?_⟩
  rw [hadv]
  norm_num

end Papers.arxiv_2508_09783
