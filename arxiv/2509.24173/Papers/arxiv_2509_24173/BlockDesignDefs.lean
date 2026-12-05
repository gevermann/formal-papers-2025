module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.SaddleClosedForm
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block Designs, Block Design Mechanisms, and Asymptotic Estimation Error

This module formalizes hypergraph block designs, parameter identities and inequalities including
Fisher's inequality for incomplete designs, complete block designs, the block-design local
differential privacy (LDP) mechanism and unbiased estimator of Park et al., and its finite-sample
and asymptotic estimation error from Section III-C of Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
Nam, and Si-Hyeon Lee, *"Fundamental Limit of Discrete Distribution Estimation under
Utility-Optimized Local Differential Privacy"* (`arXiv:2509.24173v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.BlockOf`, `Papers.arxiv_2509_24173.IsBlockDesign`,
  `Papers.arxiv_2509_24173.isBlockDesign_iff_configuration`:
  block subtype carrier `BlockOf E` equipped with `Fintype` and point-block `Membership`, hypergraph
  `(v, b, r, k, λ)`-block design predicate, and equivalence with `Configuration.IsBlockDesign`.
- `Papers.arxiv_2509_24173.IsBlockDesign.blocks_mul_blockSize_eq`,
  `Papers.arxiv_2509_24173.IsBlockDesign.replication_mul_pred_eq`,
  `Papers.arxiv_2509_24173.IsBlockDesign.blockSize_le_points`,
  `Papers.arxiv_2509_24173.IsBlockDesign.replication_le_blocks`,
  `Papers.arxiv_2509_24173.IsBlockDesign.pairCount_le_replication`,
  `Papers.arxiv_2509_24173.IsBlockDesign.eq_one_of_points_eq_one`,
  `Papers.arxiv_2509_24173.IsBlockDesign.blocks_ge_points_of_lt`:
  double-counting identities $b k = v r$ and $r(k - 1) = \lambda(v - 1)$, parameter inequalities
  $k \le v$, $r \le b$, $\lambda \le r$, single-vertex parameter determination, and Fisher's
  inequality $v \le b$ for incomplete designs ($k < v$).
- `Papers.arxiv_2509_24173.completeBlockDesign`, `Papers.arxiv_2509_24173.completeBDBlocks`,
  `Papers.arxiv_2509_24173.completeBDRep`, `Papers.arxiv_2509_24173.completeBDLambda`,
  `Papers.arxiv_2509_24173.isBlockDesign_completeBlockDesign`:
  the $(v, k)$-complete block design $\binom{[v]}{k}$ and verification of its block-design
  symmetries.
- `Papers.arxiv_2509_24173.bdMechanism`, `Papers.arxiv_2509_24173.bdEstimator1`,
  `Papers.arxiv_2509_24173.bdEstimator`,
  `Papers.arxiv_2509_24173.isMechanism_bdMechanism`,
  `Papers.arxiv_2509_24173.isLDPMechanism_bdMechanism`,
  `Papers.arxiv_2509_24173.isUnbiasedEstimator1_bdEstimator1`,
  `Papers.arxiv_2509_24173.mseAt_bdMechanism_one_eq`,
  `Papers.arxiv_2509_24173.worstCaseMSE_bdMechanism_eq`,
  `Papers.arxiv_2509_24173.asymptoticError_bdMechanism_eq`:
  the $(v, b, r, k, \lambda, \epsilon)$-block design mechanism $Q$, unbiased empirical-average
  estimator $\hat{P}$, exact $1$-sample pointwise MSE, worst-case $n$-sample MSE
  $R^{\mathrm{BD}}(v, k, \epsilon) / n$, and asymptotic error $R^{\mathrm{BD}}(v, k, \epsilon)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section III-C, Definition 2 (`\label{def:BD}`, lines 323–330): `BlockOf`, `IsBlockDesign`,
  `isBlockDesign_iff`, `isBlockDesign_iff_configuration`.
- Section III-C, Lemma 1 (`\label{bdlemma}`, lines 335–345):
  `IsBlockDesign.blocks_mul_blockSize_eq`, `IsBlockDesign.replication_mul_pred_eq`,
  `IsBlockDesign.blockSize_le_points`, `IsBlockDesign.replication_le_blocks`,
  `IsBlockDesign.pairCount_le_replication`, `IsBlockDesign.eq_one_of_points_eq_one`,
  `IsBlockDesign.blocks_ge_points_of_lt`, `completeBlockDesign_two_two_counterexample`,
  `one_point_unconstrained_lambda_witness`.
- Section III-C, Remark 2 (`\label{rmk:CBD}`, lines 347–350): `completeBlockDesign`,
  `completeBDBlocks`, `completeBDRep`, `completeBDLambda`, `isBlockDesign_completeBlockDesign`,
  `one_le_completeBDBlocks`, `one_le_completeBDRep`.
- Section III-C, Definition 3 (`\label{def:BD_mech}`, lines 354–363) and Theorem 2
  (`\label{thm:BD_opt}`, eq. (12), lines 368–373): `bdMechanism`, `isMechanism_bdMechanism`,
  `isLDPMechanism_bdMechanism`, `bdEstimator1`, `bdEstimator`, `isUnbiasedEstimator1_bdEstimator1`,
  `mseAt_bdMechanism_one_eq`, `worstCaseMSE_bdMechanism_eq`, `asymptoticError_bdMechanism_eq`.

## Formalization Notes

In Section III-C, Lemma 1 (`\label{bdlemma}`, `arXiv:2509.24173v1`, lines 335–345):

1. Equation (9) states $b \ge v \ge k$ unconditionally for any $(v, b, r, k, \lambda)$-block
   design. For the complete block design $k = v \ge 2$ with $\mathcal{E} = \{[v]\}$ (specifically
   $(v, b, r, k, \lambda) = (2, 1, 1, 2, 1) \in \mathbb{N}_{\ge 1}^5$, witnessed by
   `completeBlockDesign_two_two_counterexample`), Definition 2 holds while
   $b = 1 < 2 = v$. Fisher's inequality $b \ge v$ holds sharply for incomplete designs ($k < v$,
   proved in `IsBlockDesign.blocks_ge_points_of_lt`).
2. Line 344 states that if $v = 1$, then $(b, r, k, \lambda) = (1, 1, 1, 0)$, and equation (9)
   states $r \ge \lambda$. On a $1$-element vertex set $\mathcal{V} = [1]$ with
   $\mathcal{E} = \{[1]\}$, there are no pairs of distinct vertices, so the pairwise-balance
   condition in Definition 2 holds vacuously for every $\lambda \in \mathbb{Z}_{\ge 0}$ (witnessed
   by `one_point_unconstrained_lambda_witness`); the sharp consequences are $(b, r, k) = (1, 1, 1)$
   for $v = 1$ (`IsBlockDesign.eq_one_of_points_eq_one`) and $\lambda \le r$ for $v \ge 2$
   (`IsBlockDesign.pairCount_le_replication`).
-/

public section

open scoped BigOperators ENNReal Finset Matrix

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Hypergraph Block Carrier, Block Designs, and Configuration Bridge -/

/-- Type of blocks belonging to a hypergraph edge family `E : Finset (Finset (Fin v))`. -/
@[ext]
structure BlockOf {v : ℕ} (E : Finset (Finset (Fin v))) where
  /-- The underlying vertex subset of the block. -/
  val : Finset (Fin v)
  /-- Proof that the vertex subset belongs to `E`. -/
  property : val ∈ E
  deriving DecidableEq

/-- Canonical equivalence between `BlockOf E` and `{e : Finset (Fin v) // e ∈ E}`. -/
def BlockOf.equivSubtype {v : ℕ} (E : Finset (Finset (Fin v))) :
    BlockOf E ≃ {e : Finset (Fin v) // e ∈ E} where
  toFun b := ⟨b.val, b.property⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv b := by cases b; rfl
  right_inv s := by cases s; rfl

/-- Evaluation of `BlockOf.equivSubtype E` on a block `b`. -/
@[simp, grind =]
lemma BlockOf.equivSubtype_apply {v : ℕ} (E : Finset (Finset (Fin v))) (b : BlockOf E) :
    BlockOf.equivSubtype E b = ⟨b.val, b.property⟩ := by rfl

/-- Evaluation of `(BlockOf.equivSubtype E).symm` on a subtype element `s`. -/
@[simp, grind =]
lemma BlockOf.equivSubtype_symm_apply {v : ℕ} (E : Finset (Finset (Fin v)))
    (s : {e : Finset (Fin v) // e ∈ E}) :
    (BlockOf.equivSubtype E).symm s = ⟨s.1, s.2⟩ := by rfl

/-- Finite type structure on `BlockOf E` transported along `BlockOf.equivSubtype E`. -/
instance instFintypeBlockOf {v : ℕ} (E : Finset (Finset (Fin v))) : Fintype (BlockOf E) :=
  Fintype.ofEquiv {e : Finset (Fin v) // e ∈ E} (BlockOf.equivSubtype E).symm

/-- The cardinality of `BlockOf E` equals `#E`. -/
@[simp, grind =]
lemma card_blockOf {v : ℕ} (E : Finset (Finset (Fin v))) :
    Fintype.card (BlockOf E) = E.card := by
  rw [Fintype.card_congr (BlockOf.equivSubtype E), Fintype.card_coe]

/-- Summing a function of `y.val` over `y : BlockOf E` equals summing over `e ∈ E`. -/
lemma sum_blockOf {v : ℕ} {M : Type*} [AddCommMonoid M] (E : Finset (Finset (Fin v)))
    (g : Finset (Fin v) → M) :
    (∑ y : BlockOf E, g y.val) = ∑ e ∈ E, g e := by
  rw [← Equiv.sum_comp (BlockOf.equivSubtype E).symm]
  exact Finset.sum_coe_sort E g

/-- Point-block incidence on `BlockOf E` given by membership in the underlying `Finset`. -/
instance instMembershipBlockOf {v : ℕ} (E : Finset (Finset (Fin v))) :
    Membership (Fin v) (BlockOf E) :=
  ⟨fun b x ↦ x ∈ b.val⟩

/-- Membership `x ∈ b` for `b : BlockOf E` is membership in `b.val`. -/
@[simp, grind =]
lemma mem_blockOf_iff {v : ℕ} {E : Finset (Finset (Fin v))} {x : Fin v} {b : BlockOf E} :
    x ∈ b ↔ x ∈ b.val := by rfl

/-- Decidable point-block incidence on `BlockOf E`. -/
instance instDecidableMemBlockOf {v : ℕ} (E : Finset (Finset (Fin v))) (x : Fin v)
    (b : BlockOf E) : Decidable (x ∈ b) :=
  inferInstanceAs (Decidable (x ∈ b.val))

/-- A hypergraph `(Fin v, E)` with `E : Finset (Finset (Fin v))` is a `(v, b, r, k, lam)`-block
design if `#E = b`, every block in `E` has cardinality `k`, every vertex in `Fin v` belongs to `r`
blocks of `E`, and every pair of distinct vertices in `Fin v` belongs to `lam` common blocks of
`E`. -/
def IsBlockDesign (v b r k lam : ℕ) (E : Finset (Finset (Fin v))) : Prop :=
  E.card = b ∧
  (∀ e ∈ E, e.card = k) ∧
  (∀ x : Fin v, (E.filter (x ∈ ·)).card = r) ∧
  (∀ x x' : Fin v, x ≠ x' → (E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)).card = lam)

/-- Definitional unfolding of `IsBlockDesign`. -/
lemma isBlockDesign_def (v b r k lam : ℕ) (E : Finset (Finset (Fin v))) :
    IsBlockDesign v b r k lam E =
      (E.card = b ∧
        (∀ e ∈ E, e.card = k) ∧
        (∀ x : Fin v, (E.filter (x ∈ ·)).card = r) ∧
        (∀ x x' : Fin v, x ≠ x' → (E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)).card = lam)) := by rfl

/-- Explicit characterization of `IsBlockDesign`. -/
@[simp, grind =]
lemma isBlockDesign_iff {v b r k lam : ℕ} {E : Finset (Finset (Fin v))} :
    IsBlockDesign v b r k lam E ↔
      E.card = b ∧
      (∀ e ∈ E, e.card = k) ∧
      (∀ x : Fin v, (E.filter (x ∈ ·)).card = r) ∧
      (∀ x x' : Fin v, x ≠ x' → (E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)).card = lam) := by rfl

/-- Number of blocks `#E = b` in a `(v, b, r, k, lam)`-block design. -/
lemma IsBlockDesign.card_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) : E.card = b :=
  h.1

/-- Uniform block size `#e = k` for every `e ∈ E` in a `(v, b, r, k, lam)`-block design. -/
lemma IsBlockDesign.card_block_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) {e : Finset (Fin v)} (he : e ∈ E) : e.card = k :=
  h.2.1 e he

/-- Vertex replication count `#(E.filter (x ∈ ·)) = r` in a `(v, b, r, k, lam)`-block design. -/
lemma IsBlockDesign.card_filter_mem_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (x : Fin v) : (E.filter (x ∈ ·)).card = r :=
  h.2.2.1 x

/-- Pairwise co-occurrence count `#(E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)) = lam` for distinct
vertices `x ≠ x'` in a `(v, b, r, k, lam)`-block design. -/
lemma IsBlockDesign.card_filter_pair_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) {x x' : Fin v} (hne : x ≠ x') :
    (E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)).card = lam :=
  h.2.2.2 x x' hne

private lemma pointCount_blockOf {v : ℕ} (E : Finset (Finset (Fin v))) (y : BlockOf E) :
    Configuration.pointCount (Fin v) y = y.val.card := by
  change Nat.card {x : Fin v // x ∈ y.val} = y.val.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma pairLineCount_blockOf {v : ℕ} (E : Finset (Finset (Fin v))) (x x' : Fin v) :
    Configuration.pairLineCount (BlockOf E) x x' =
      (E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)).card := by
  rw [Configuration.pairLineCount_def]
  let equiv : {y : BlockOf E // x ∈ y ∧ x' ∈ y} ≃
      {e : Finset (Fin v) // e ∈ E.filter (fun e ↦ x ∈ e ∧ x' ∈ e)} :=
    { toFun := fun y ↦ ⟨y.1.val, Finset.mem_filter.mpr ⟨y.1.property, y.2⟩⟩
      invFun := fun e ↦ ⟨⟨e.1, (Finset.mem_filter.mp e.2).1⟩, (Finset.mem_filter.mp e.2).2⟩
      left_inv := fun y ↦ by ext; rfl
      right_inv := fun e ↦ by ext; rfl }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Bridge between hypergraph `IsBlockDesign` and `Configuration.IsBlockDesign` on
`(Fin v, BlockOf E)`. -/
theorem isBlockDesign_iff_configuration {v b r k lam : ℕ} {E : Finset (Finset (Fin v))} :
    IsBlockDesign v b r k lam E ↔
      E.card = b ∧
      (∀ x : Fin v, (E.filter (x ∈ ·)).card = r) ∧
      Configuration.IsBlockDesign (Fin v) (BlockOf E) k lam := by
  rw [isBlockDesign_iff, Configuration.isBlockDesign_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hb, hk, hr, hlam⟩
    refine ⟨hb, hr, ⟨fun _ ↦ inferInstance, fun y ↦ ?_⟩, fun _ ↦ inferInstance,
      fun {x x'} hne ↦ ?_⟩
    · rw [pointCount_blockOf]
      exact hk y.val y.property
    · rw [pairLineCount_blockOf]
      exact hlam x x' hne
  · rintro ⟨hb, hr, ⟨_, hk⟩, _, hlam⟩
    refine ⟨hb, fun e he ↦ ?_, hr, fun x x' hne ↦ ?_⟩
    · simpa only [pointCount_blockOf] using hk ⟨e, he⟩
    · simpa only [pairLineCount_blockOf] using hlam hne

/-! ### Section 2: Block Design Parameter Identities, Fisher's Inequality, and Errata Witnesses -/

/-- Total incidence double-counting identity $b k = v r$ for any $(v, b, r, k, \lambda)$-block
design. -/
theorem IsBlockDesign.blocks_mul_blockSize_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) :
    b * k = v * r := by
  have hleft : (∑ e ∈ E, ∑ x : Fin v, if x ∈ e then (1 : ℕ) else 0) = b * k := by
    have hcard : ∀ e ∈ E, (∑ x : Fin v, if x ∈ e then (1 : ℕ) else 0) = k := by
      intro e he
      have hfilt : (Finset.univ : Finset (Fin v)).filter (· ∈ e) = e := by
        ext x
        simp
      rw [Finset.sum_boole, Nat.cast_id, hfilt, h.card_block_eq he]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, h.card_eq, smul_eq_mul]
  have hright : (∑ e ∈ E, ∑ x : Fin v, if x ∈ e then (1 : ℕ) else 0) = v * r := by
    rw [Finset.sum_comm]
    have hdeg : ∀ x : Fin v, (∑ e ∈ E, if x ∈ e then (1 : ℕ) else 0) = r := by
      intro x
      rw [Finset.sum_boole, Nat.cast_id, h.card_filter_mem_eq x]
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hleft.symm.trans hright

/-- Pointed-pair double-counting identity $r(k - 1) = \lambda(v - 1)$ for any
$(v, b, r, k, \lambda)$-block design on at least one vertex ($1 \le v$). -/
theorem IsBlockDesign.replication_mul_pred_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) :
    r * (k - 1) = lam * (v - 1) := by
  let x₀ : Fin v := ⟨0, hv⟩
  have hleft :
      (∑ e ∈ E, ∑ x' ∈ Finset.univ.erase x₀, if x₀ ∈ e ∧ x' ∈ e then (1 : ℕ) else 0) =
        r * (k - 1) := by
    have hinner : ∀ e ∈ E,
        (∑ x' ∈ Finset.univ.erase x₀, if x₀ ∈ e ∧ x' ∈ e then (1 : ℕ) else 0) =
          if x₀ ∈ e then k - 1 else 0 := by
      intro e he
      by_cases hx₀ : x₀ ∈ e
      · simp only [hx₀, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.univ.erase x₀).filter (· ∈ e) = e.erase x₀ := by
          ext x'
          simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem hx₀, h.card_block_eq he]
      · simp [hx₀]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const,
      h.card_filter_mem_eq x₀, smul_eq_mul]
  have hright :
      (∑ e ∈ E, ∑ x' ∈ Finset.univ.erase x₀, if x₀ ∈ e ∧ x' ∈ e then (1 : ℕ) else 0) =
        lam * (v - 1) := by
    rw [Finset.sum_comm]
    have hpair : ∀ x' ∈ Finset.univ.erase x₀,
        (∑ e ∈ E, if x₀ ∈ e ∧ x' ∈ e then (1 : ℕ) else 0) = lam := by
      intro x' hx'
      rw [Finset.sum_boole, Nat.cast_id]
      exact h.card_filter_pair_eq (Finset.ne_of_mem_erase hx').symm
    rw [Finset.sum_congr rfl hpair, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  exact hleft.symm.trans hright

/-- Every nonempty $(v, b, r, k, \lambda)$-block design ($1 \le b$) satisfies $k \le v$. -/
theorem IsBlockDesign.blockSize_le_points {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) :
    k ≤ v := by
  have hpos : 0 < E.card := by
    rw [h.card_eq]
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  calc
    k = e.card := (h.card_block_eq he).symm
    _ ≤ Fintype.card (Fin v) := e.card_le_univ
    _ = v := Fintype.card_fin v

/-- In any $(v, b, r, k, \lambda)$-block design on at least one vertex ($1 \le v$), $r \le b$. -/
theorem IsBlockDesign.replication_le_blocks {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) :
    r ≤ b := by
  let x₀ : Fin v := ⟨0, hv⟩
  calc
    r = (E.filter (x₀ ∈ ·)).card := (h.card_filter_mem_eq x₀).symm
    _ ≤ E.card := Finset.card_filter_le E (x₀ ∈ ·)
    _ = b := h.card_eq

/-- In any $(v, b, r, k, \lambda)$-block design on at least two vertices ($2 \le v$),
$\lambda \le r$. -/
theorem IsBlockDesign.pairCount_le_replication {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 2 ≤ v) :
    lam ≤ r := by
  let x₀ : Fin v := ⟨0, by omega⟩
  let x₁ : Fin v := ⟨1, by omega⟩
  have hne : x₀ ≠ x₁ := Fin.ne_of_val_ne (by simp [x₀, x₁])
  calc
    lam = (E.filter (fun e ↦ x₀ ∈ e ∧ x₁ ∈ e)).card := (h.card_filter_pair_eq hne).symm
    _ ≤ (E.filter (x₀ ∈ ·)).card := by
          refine Finset.card_le_card (fun e he ↦ ?_)
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    _ = r := h.card_filter_mem_eq x₀

/-- If $1 \le b$ and $1 \le k$ in a $(v, b, r, k, \lambda)$-block design, then $1 \le r$. -/
lemma IsBlockDesign.one_le_replication {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    1 ≤ r := by
  have hbk := h.blocks_mul_blockSize_eq
  have hpos : 1 ≤ b * k := Nat.mul_le_mul hb hk
  rw [hbk] at hpos
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at hpos
  · exact hr

/-- If $1 \le v$ and $1 \le r$ in a $(v, b, r, k, \lambda)$-block design, then $1 \le k$. -/
lemma IsBlockDesign.one_le_blockSize {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) (hr : 1 ≤ r) :
    1 ≤ k := by
  let x₀ : Fin v := ⟨0, hv⟩
  have hpos : 0 < (E.filter (x₀ ∈ ·)).card := by
    rw [h.card_filter_mem_eq x₀]
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at he
  rw [← h.card_block_eq he.1]
  exact Finset.card_pos.mpr ⟨x₀, he.2⟩

/-- On a single vertex ($v = 1$), any $(1, b, r, k, \lambda)$-block design with $1 \le b$ and
$1 \le k$ satisfies $b = 1$, $r = 1$, and $k = 1$. -/
theorem IsBlockDesign.eq_one_of_points_eq_one {b r k lam : ℕ} {E : Finset (Finset (Fin 1))}
    (h : IsBlockDesign 1 b r k lam E) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    b = 1 ∧ r = 1 ∧ k = 1 := by
  have hkv : k ≤ 1 := h.blockSize_le_points hb
  have hk_eq : k = 1 := by omega
  have hsub : E ⊆ (Finset.univ : Finset (Fin 1)).powersetCard 1 := by
    intro e he
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ e, (h.card_block_eq he).trans hk_eq⟩
  have hb_le : b ≤ 1 := by
    calc
      b = E.card := h.card_eq.symm
      _ ≤ ((Finset.univ : Finset (Fin 1)).powersetCard 1).card := Finset.card_le_card hsub
      _ = 1 := by decide
  have hb_eq : b = 1 := by omega
  have hmul := h.blocks_mul_blockSize_eq
  rw [hb_eq, hk_eq] at hmul
  exact ⟨hb_eq, by omega, hk_eq⟩

/-- **Fisher's inequality for incomplete block designs**: if $(v, b, r, k, \lambda)$ is a block
design with $k < v$ and $1 \le r$ (automatically ensuring $1 \le k$ and $2 \le v$), then
$v \le b$. -/
theorem IsBlockDesign.blocks_ge_points_of_lt {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hkv : k < v) (hr1 : 1 ≤ r) :
    v ≤ b := by
  have hv1 : 1 ≤ v := by omega
  have hk1 : 1 ≤ k := h.one_le_blockSize hv1 hr1
  have hrel := h.replication_mul_pred_eq hv1
  have hlam_lt : lam < r := by
    by_contra hge
    push Not at hge
    have h1 : r * (k - 1) < r * (v - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hr1
    have h2 : r * (v - 1) ≤ lam * (v - 1) := Nat.mul_le_mul_right (v - 1) hge
    omega
  have hrl_pos : (0 : ℝ) < (r : ℝ) - (lam : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hlam_lt)
  let N : Matrix (Fin v) (BlockOf E) ℝ :=
    Matrix.of fun x y ↦ if x ∈ y.val then 1 else 0
  have hgram : ∀ x x' : Fin v,
      (∑ y : BlockOf E, N x y * N x' y) =
        (if x = x' then (r : ℝ) - (lam : ℝ) else 0) + (lam : ℝ) := by
    intro x x'
    have hsum : (∑ y : BlockOf E, N x y * N x' y) =
        ∑ e ∈ E, (if x ∈ e then (1 : ℝ) else 0) * (if x' ∈ e then (1 : ℝ) else 0) :=
      sum_blockOf E (fun e ↦ (if x ∈ e then (1 : ℝ) else 0) * (if x' ∈ e then (1 : ℝ) else 0))
    rw [hsum]
    rcases eq_or_ne x x' with rfl | hne
    · have hdiag : ∀ e ∈ E,
          (if x ∈ e then (1 : ℝ) else 0) * (if x ∈ e then (1 : ℝ) else 0) =
            if x ∈ e then (1 : ℝ) else 0 := by
        intro e _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hdiag, Finset.sum_boole, h.card_filter_mem_eq x]
      simp
    · have hoff : ∀ e ∈ E,
          (if x ∈ e then (1 : ℝ) else 0) * (if x' ∈ e then (1 : ℝ) else 0) =
            if x ∈ e ∧ x' ∈ e then (1 : ℝ) else 0 := by
        intro e _
        by_cases hx : x ∈ e <;> by_cases hx' : x' ∈ e <;> simp [hx, hx']
      rw [Finset.sum_congr rfl hoff, Finset.sum_boole, h.card_filter_pair_eq hne]
      simp [hne]
  have hquad : ∀ z : Fin v → ℝ,
      (∑ y : BlockOf E, ((Nᵀ *ᵥ z) y) ^ 2) =
        ((r : ℝ) - (lam : ℝ)) * (∑ x : Fin v, (z x) ^ 2) +
          (lam : ℝ) * (∑ x : Fin v, z x) ^ 2 := by
    intro z
    have hmv : ∀ y : BlockOf E,
        ((Nᵀ *ᵥ z) y) ^ 2 =
          ∑ x : Fin v, ∑ x' : Fin v, z x * z x' * (N x y * N x' y) := by
      intro y
      have happly : (Nᵀ *ᵥ z) y = ∑ x : Fin v, N x y * z x := by
        simp [Matrix.mulVec, dotProduct]
      rw [happly, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ ↦ by ring)
    simp_rw [hmv]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : Fin v, ∑ y : BlockOf E, ∑ x' : Fin v, z x * z x' * (N x y * N x' y)) =
          ∑ x : Fin v, ∑ x' : Fin v, z x * z x' * ∑ y : BlockOf E, N x y * N x' y := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x' _ ↦ (Finset.mul_sum _ _ _).symm)
    rw [hswap]
    simp_rw [hgram, mul_add]
    simp only [Finset.sum_add_distrib]
    have hpart1 :
        (∑ x : Fin v, ∑ x' : Fin v,
            z x * z x' * (if x = x' then (r : ℝ) - (lam : ℝ) else 0)) =
          ((r : ℝ) - (lam : ℝ)) * ∑ x : Fin v, (z x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Finset.sum_eq_single x]
      · simp [sq, mul_comm]
      · intro x' _ hxx'
        simp [hxx'.symm]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    have hpart2 :
        (∑ x : Fin v, ∑ x' : Fin v, z x * z x' * (lam : ℝ)) =
          (lam : ℝ) * (∑ x : Fin v, z x) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ ↦ by ring)
    rw [hpart1, hpart2]
  have hinj : Function.Injective (Matrix.mulVecLin Nᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
    have hq := hquad z
    rw [hz] at hq
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hq
    have hlam_nonneg : 0 ≤ (lam : ℝ) * (∑ x : Fin v, z x) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg lam) (sq_nonneg _)
    have hsq_nonneg : 0 ≤ ∑ x : Fin v, (z x) ^ 2 :=
      Finset.sum_nonneg (fun x _ ↦ sq_nonneg (z x))
    have hprod_le : ((r : ℝ) - (lam : ℝ)) * (∑ x : Fin v, (z x) ^ 2) ≤ 0 := by
      linarith
    have hsum_zero : (∑ x : Fin v, (z x) ^ 2) = 0 := by
      nlinarith
    have hall_zero : ∀ x ∈ (Finset.univ : Finset (Fin v)), (z x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ sq_nonneg (z x))).mp hsum_zero
    ext x
    exact sq_eq_zero_iff.mp (hall_zero x (Finset.mem_univ x))
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi ℝ, Fintype.card_fin, card_blockOf, h.card_eq] using hdim

/-- Variant of Fisher's inequality assuming $1 \le b$, $1 \le k$, and $k < v$. -/
theorem IsBlockDesign.blocks_ge_points_of_one_le {v b r k lam : ℕ}
    {E : Finset (Finset (Fin v))} (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k)
    (hkv : k < v) :
    v ≤ b :=
  h.blocks_ge_points_of_lt hkv (h.one_le_replication hb hk1)

/-- Genuine-carrier counterexample to the unguarded inequality $b \ge v$: the $(2, 2)$-complete
block design $E = \{\mathrm{univ}\}$ on `Fin 2` has $(v, b, r, k, \lambda) = (2, 1, 1, 2, 1) \in
\mathbb{N}_{\ge 1}^5$ and satisfies `IsBlockDesign 2 1 1 2 1 E`, yet $b = 1 < 2 = v$. -/
theorem completeBlockDesign_two_two_counterexample :
    IsBlockDesign 2 1 1 2 1 ({Finset.univ} : Finset (Finset (Fin 2))) ∧ ¬ (2 ≤ 1) := by
  refine ⟨?_, by omega⟩
  rw [isBlockDesign_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton.mp he]
    decide
  · intro x
    fin_cases x <;> decide
  · intro x x' hne
    fin_cases x <;> fin_cases x' <;>
      [exact absurd rfl hne; decide; decide; exact absurd rfl hne]

/-- On a $1$-element vertex set `Fin 1`, `E = {Finset.univ}` satisfies
`IsBlockDesign 1 1 1 1 lam E` for every `lam : ℕ` because distinct-vertex pairwise balance is
vacuous on `Fin 1`. -/
theorem one_point_unconstrained_lambda_witness (lam : ℕ) :
    IsBlockDesign 1 1 1 1 lam ({Finset.univ} : Finset (Finset (Fin 1))) := by
  rw [isBlockDesign_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton.mp he]
    decide
  · intro x
    fin_cases x
    decide
  · intro x x' hne
    exact False.elim (hne (Subsingleton.elim x x'))

/-! ### Section 3: Complete Block Designs -/

/-- The $(v, k)$-complete block design consisting of all $k$-element subsets of `Fin v`. -/
def completeBlockDesign (v k : ℕ) : Finset (Finset (Fin v)) :=
  (Finset.univ : Finset (Fin v)).powersetCard k

/-- Definitional unfolding of `completeBlockDesign`. -/
lemma completeBlockDesign_def (v k : ℕ) :
    completeBlockDesign v k = (Finset.univ : Finset (Fin v)).powersetCard k := by rfl

/-- Number of blocks $\binom{v}{k}$ in the $(v, k)$-complete block design. -/
def completeBDBlocks (v k : ℕ) : ℕ :=
  Nat.choose v k

/-- Definitional unfolding of `completeBDBlocks`. -/
lemma completeBDBlocks_def (v k : ℕ) :
    completeBDBlocks v k = Nat.choose v k := by rfl

/-- Vertex replication number $\binom{v - 1}{k - 1}$ in the $(v, k)$-complete block design. -/
def completeBDRep (v k : ℕ) : ℕ :=
  Nat.choose (v - 1) (k - 1)

/-- Definitional unfolding of `completeBDRep`. -/
lemma completeBDRep_def (v k : ℕ) :
    completeBDRep v k = Nat.choose (v - 1) (k - 1) := by rfl

/-- Pairwise co-occurrence count in the $(v, k)$-complete block design ($0$ when $k = 1$, and
$\binom{v - 2}{k - 2}$ otherwise). -/
def completeBDLambda (v k : ℕ) : ℕ :=
  if k = 1 then 0 else Nat.choose (v - 2) (k - 2)

/-- Definitional unfolding of `completeBDLambda`. -/
lemma completeBDLambda_def (v k : ℕ) :
    completeBDLambda v k = if k = 1 then 0 else Nat.choose (v - 2) (k - 2) := by rfl

/-- When $k \le v$, the $(v, k)$-complete block design has at least one block
($1 \le \binom{v}{k}$). -/
lemma one_le_completeBDBlocks {v k : ℕ} (hkv : k ≤ v) :
    1 ≤ completeBDBlocks v k :=
  Nat.choose_pos hkv

/-- When $k \le v$, the $(v, k)$-complete block design has positive replication parameter
($1 \le \binom{v - 1}{k - 1}$). -/
lemma one_le_completeBDRep {v k : ℕ} (hkv : k ≤ v) :
    1 ≤ completeBDRep v k :=
  Nat.choose_pos (Nat.sub_le_sub_right hkv 1)

/-- For any $1 \le k \le v$, `completeBlockDesign v k` is a
`(v, completeBDBlocks v k, completeBDRep v k, k, completeBDLambda v k)`-block design. -/
theorem isBlockDesign_completeBlockDesign {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k ≤ v) :
    IsBlockDesign v (completeBDBlocks v k) (completeBDRep v k) k (completeBDLambda v k)
      (completeBlockDesign v k) := by
  have hv1 : 1 ≤ v := le_trans hk1 hkv
  rw [isBlockDesign_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [completeBlockDesign_def, completeBDBlocks_def, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro e he
    rw [completeBlockDesign_def, Finset.mem_powersetCard] at he
    exact he.2
  · intro x
    rw [completeBlockDesign_def, completeBDRep_def]
    have hcard_erase : ((Finset.univ : Finset (Fin v)).erase x).card = v - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_erase, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun e _ ↦ e.erase x) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase x (Finset.subset_univ e), ?_⟩
      rw [Finset.card_erase_of_mem he.2, he.1.2]
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter] at he₁ he₂
      rw [← Finset.insert_erase he₁.2, ← Finset.insert_erase he₂.2, heq]
    · intro d hd
      rw [Finset.mem_powersetCard] at hd
      have hx_not : x ∉ d := fun hxd ↦ (Finset.mem_erase.mp (hd.1 hxd)).1 rfl
      refine ⟨insert x d, ?_, Finset.erase_insert hx_not⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x d⟩
      rw [Finset.card_insert_of_notMem hx_not, hd.2]
      omega
  · intro x x' hne
    rw [completeBlockDesign_def, completeBDLambda_def]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_powersetCard, not_and]
      intro e he hx hx'
      have hpair : ({x, x'} : Finset (Fin v)) ⊆ e := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx
        · exact Finset.mem_singleton.mp hz' ▸ hx'
      have hle := Finset.card_le_card hpair
      rw [Finset.card_pair hne, he.2] at hle
      omega
    · have hk_ne : k ≠ 1 := by omega
      simp only [hk_ne, ↓reduceIte]
      have hx'_mem : x' ∈ (Finset.univ : Finset (Fin v)).erase x :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x'⟩
      have hcard_erase2 : (((Finset.univ : Finset (Fin v)).erase x).erase x').card = v - 2 := by
        rw [Finset.card_erase_of_mem hx'_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hcard_erase2, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun e _ ↦ (e.erase x).erase x') ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter, Finset.mem_powersetCard] at he
        rw [Finset.mem_powersetCard]
        have hx'e : x' ∈ e.erase x := Finset.mem_erase.mpr ⟨hne.symm, he.2.2⟩
        refine ⟨Finset.erase_subset_erase x' (Finset.erase_subset_erase x (Finset.subset_univ e)),
          ?_⟩
        rw [Finset.card_erase_of_mem hx'e, Finset.card_erase_of_mem he.2.1, he.1.2]
        omega
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_filter] at he₁ he₂
        have hx'₁ : x' ∈ e₁.erase x := Finset.mem_erase.mpr ⟨hne.symm, he₁.2.2⟩
        have hx'₂ : x' ∈ e₂.erase x := Finset.mem_erase.mpr ⟨hne.symm, he₂.2.2⟩
        have heq1 : e₁.erase x = e₂.erase x := by
          rw [← Finset.insert_erase hx'₁, ← Finset.insert_erase hx'₂, heq]
        rw [← Finset.insert_erase he₁.2.1, ← Finset.insert_erase he₂.2.1, heq1]
      · intro d hd
        rw [Finset.mem_powersetCard] at hd
        have hx'_not : x' ∉ d := fun hxd ↦ (Finset.mem_erase.mp (hd.1 hxd)).1 rfl
        have hx_not : x ∉ d :=
          fun hxd ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hd.1 hxd)).2).1 rfl
        have hx_not_ins : x ∉ insert x' d := by
          rw [Finset.mem_insert]
          rintro (h | h)
          · exact hne h
          · exact hx_not h
        refine ⟨insert x (insert x' d), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self x' d)⟩
          rw [Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hx'_not, hd.2]
          omega
        · rw [Finset.erase_insert hx_not_ins, Finset.erase_insert hx'_not]

/-! ### Section 4: Block Design Mechanism, Unbiased Estimator, and Estimation Error -/

/-- The $(v, b, r, k, \lambda, \epsilon)$-block design privacy mechanism
$Q : \mathrm{Fin}\,v \to \mathrm{BlockOf}\,E \to \mathbb{R}$ assigning probability
$e^\epsilon / (r e^\epsilon + b - r)$ when $x \in y$ and $1 / (r e^\epsilon + b - r)$ when
$x \notin y$. -/
noncomputable def bdMechanism {v : ℕ} (E : Finset (Finset (Fin v))) (b r : ℕ) (ε : ℝ)
    (x : Fin v) (y : BlockOf E) : ℝ :=
  (if x ∈ y.val then Real.exp ε else 1) / ((r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ))

/-- Definitional unfolding of `bdMechanism`. -/
lemma bdMechanism_def {v : ℕ} (E : Finset (Finset (Fin v))) (b r : ℕ) (ε : ℝ) :
    bdMechanism E b r ε =
      fun x y ↦ (if x ∈ y.val then Real.exp ε else 1) /
        ((r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ)) := by rfl

/-- Evaluation of `bdMechanism` at `(x, y)`. -/
@[simp, grind =]
lemma bdMechanism_apply {v : ℕ} (E : Finset (Finset (Fin v))) (b r : ℕ) (ε : ℝ)
    (x : Fin v) (y : BlockOf E) :
    bdMechanism E b r ε x y =
      (if x ∈ y.val then Real.exp ε else 1) / ((r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ)) := by rfl

private lemma bdMechanism_denom_pos {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) (hb : 1 ≤ b) (ε : ℝ) :
    0 < (r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ) := by
  have hrb : (r : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (h.replication_le_blocks hv)
  have hb_pos : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
    linarith
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hexp_pos : 0 < (r : ℝ) * Real.exp ε := mul_pos hr_pos (Real.exp_pos ε)
    linarith

/-- For any $(v, b, r, k, \lambda)$-block design with $1 \le v$ and $1 \le b$,
`bdMechanism E b r ε` is a valid row-stochastic privacy mechanism. -/
theorem isMechanism_bdMechanism {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) (hb : 1 ≤ b) (ε : ℝ) :
    IsMechanism (bdMechanism E b r ε) := by
  have hden : 0 < (r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ) := bdMechanism_denom_pos h hv hb ε
  rw [isMechanism_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [bdMechanism_apply]
    refine div_nonneg ?_ hden.le
    split_ifs
    · exact (Real.exp_pos ε).le
    · norm_num
  · simp_rw [bdMechanism_apply, ← Finset.sum_div]
    rw [sum_blockOf E (fun e ↦ if x ∈ e then Real.exp ε else 1)]
    have hsplit : ∀ e : Finset (Fin v),
        (if x ∈ e then Real.exp ε else 1) =
          1 + if x ∈ e then Real.exp ε - 1 else 0 := by
      intro e
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, h.card_eq, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, h.card_filter_mem_eq x, nsmul_eq_mul]
    have hnum : (b : ℝ) + (r : ℝ) * (Real.exp ε - 1) =
        (r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ) := by ring
    rw [hnum, div_self hden.ne']

/-- For any $(v, b, r, k, \lambda)$-block design with $1 \le v$, $1 \le b$, and $0 \le \epsilon$,
`bdMechanism E b r ε` is an $\epsilon$-LDP mechanism. -/
theorem isLDPMechanism_bdMechanism {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLDPMechanism v ε (bdMechanism E b r ε) := by
  have hden : 0 < (r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ) := bdMechanism_denom_pos h hv hb ε
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [isLDPMechanism_iff]
  refine ⟨isMechanism_bdMechanism h hv hb ε, fun x x' y ↦ ?_⟩
  rw [bdMechanism_apply, bdMechanism_apply, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hden.le
  by_cases hx : x ∈ y.val <;> by_cases hx' : x' ∈ y.val <;> simp only [hx, hx', ↓reduceIte]
  · nlinarith [Real.exp_pos ε]
  · linarith
  · nlinarith [Real.exp_pos ε]
  · linarith

/-- Park et al.'s $1$-sample unbiased estimator $\hat{P}_1 : \mathrm{BlockOf}\,E \to
\mathrm{Fin}\,v \to \mathbb{R}$ for the block design mechanism with uniformity parameter $k$ and
privacy budget $\epsilon$. -/
noncomputable def bdEstimator1 {v : ℕ} (E : Finset (Finset (Fin v))) (k : ℕ) (ε : ℝ)
    (y : BlockOf E) (x : Fin v) : ℝ :=
  if x ∈ y.val then
    1 + ((v : ℝ) - 1) / ((k : ℝ) * (Real.exp ε - 1))
  else
    -(((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1)) /
      (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1))

/-- Definitional unfolding of `bdEstimator1`. -/
lemma bdEstimator1_def {v : ℕ} (E : Finset (Finset (Fin v))) (k : ℕ) (ε : ℝ) :
    bdEstimator1 E k ε =
      fun y x ↦
        if x ∈ y.val then
          1 + ((v : ℝ) - 1) / ((k : ℝ) * (Real.exp ε - 1))
        else
          -(((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1)) /
            (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) := by rfl

/-- Evaluation of `bdEstimator1` at `(y, x)`. -/
@[simp, grind =]
lemma bdEstimator1_apply {v : ℕ} (E : Finset (Finset (Fin v))) (k : ℕ) (ε : ℝ)
    (y : BlockOf E) (x : Fin v) :
    bdEstimator1 E k ε y x =
      if x ∈ y.val then
        1 + ((v : ℝ) - 1) / ((k : ℝ) * (Real.exp ε - 1))
      else
        -(((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1)) /
          (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) := by rfl

/-- Empirical-average $n$-sample estimator $\hat{P}_n(y^n) = \frac{1}{n} \sum_{j=1}^n
\hat{P}_1(y_j)$ for a block design mechanism. -/
noncomputable def bdEstimator {v : ℕ} (E : Finset (Finset (Fin v))) (k : ℕ) (ε : ℝ) (n : ℕ) :
    (Fin n → BlockOf E) → Fin v → ℝ :=
  empAvgEstimator (bdEstimator1 E k ε) n

/-- Definitional unfolding of `bdEstimator`. -/
lemma bdEstimator_def {v : ℕ} (E : Finset (Finset (Fin v))) (k : ℕ) (ε : ℝ) (n : ℕ) :
    bdEstimator E k ε n = empAvgEstimator (bdEstimator1 E k ε) n := by rfl

/-- Evaluation of `bdEstimator` at `(yn, x)`. -/
@[simp, grind =]
lemma bdEstimator_apply {v : ℕ} (E : Finset (Finset (Fin v))) (k : ℕ) (ε : ℝ) (n : ℕ)
    (yn : Fin n → BlockOf E) (x : Fin v) :
    bdEstimator E k ε n yn x = empAvgEstimator (bdEstimator1 E k ε) n yn x := by rfl

private lemma card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter (fun a ↦ ¬ p a)).card = s.card - (s.filter p).card := by
  have hsum : (s.filter p).card + (s.filter (fun a ↦ ¬ p a)).card = s.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))
  omega

private noncomputable def bdScale (v k : ℕ) (ε : ℝ) : ℝ :=
  ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) / ((v : ℝ) * (Real.exp ε - 1))

private lemma bdEstimator1_sub_inv_eq {v k : ℕ} (E : Finset (Finset (Fin v))) {ε : ℝ}
    (hk1 : 1 ≤ k) (hkv : k < v) (hε : 0 < ε) (y : BlockOf E) (x : Fin v) :
    bdEstimator1 E k ε y x - 1 / (v : ℝ) =
      if x ∈ y.val then bdScale v k ε / (k : ℝ) else -bdScale v k ε / ((v : ℝ) - (k : ℝ)) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk_ne : (v : ℝ) - (k : ℝ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hkv))
  have hexp_ne : Real.exp ε - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  rw [bdEstimator1_apply]
  by_cases hx : x ∈ y.val <;> simp only [hx, ↓reduceIte, bdScale] <;>
    field_simp [hv_ne, hk_ne, hvk_ne, hexp_ne] <;> ring

private lemma sum_bdEstimator1_sub_inv_sq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hk1 : 1 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε)
    (y : BlockOf E) :
    (∑ x : Fin v, (bdEstimator1 E k ε y x - 1 / (v : ℝ)) ^ 2) = bdError v k ε := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk_ne : (v : ℝ) - (k : ℝ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hkv))
  have hexp_ne : Real.exp ε - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  simp_rw [bdEstimator1_sub_inv_eq E hk1 hkv hε y]
  let f : Fin v → ℝ := fun x ↦
    (if x ∈ y.val then bdScale v k ε / (k : ℝ)
      else -bdScale v k ε / ((v : ℝ) - (k : ℝ))) ^ 2
  change (∑ x ∈ (Finset.univ : Finset (Fin v)), f x) = bdError v k ε
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin v)) (· ∈ y.val) f]
  have hfilt_in : (Finset.univ : Finset (Fin v)).filter (· ∈ y.val) = y.val := by
    ext x
    simp
  have hin : (∑ x ∈ (Finset.univ : Finset (Fin v)).filter (· ∈ y.val), f x) =
      (k : ℝ) * (bdScale v k ε / (k : ℝ)) ^ 2 := by
    rw [hfilt_in]
    have hcongr : ∀ x ∈ y.val, f x = (bdScale v k ε / (k : ℝ)) ^ 2 :=
      fun x hx ↦ by simp [f, hx]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, h.card_block_eq y.property, nsmul_eq_mul]
  have hout : (∑ x ∈ (Finset.univ : Finset (Fin v)).filter (fun x ↦ x ∉ y.val), f x) =
      ((v : ℝ) - (k : ℝ)) * (-bdScale v k ε / ((v : ℝ) - (k : ℝ))) ^ 2 := by
    have hcongr : ∀ x ∈ (Finset.univ : Finset (Fin v)).filter (fun x ↦ x ∉ y.val),
        f x = (-bdScale v k ε / ((v : ℝ) - (k : ℝ))) ^ 2 := by
      intro x hx
      simp [f, (Finset.mem_filter.mp hx).2]
    have hcard_out : ((Finset.univ : Finset (Fin v)).filter (fun x ↦ x ∉ y.val)).card = v - k := by
      rw [card_filter_not_eq (Finset.univ : Finset (Fin v)) (· ∈ y.val), hfilt_in,
        Finset.card_univ, Fintype.card_fin, h.card_block_eq y.property]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_out, nsmul_eq_mul,
      Nat.cast_sub hkv.le]
  rw [hin, hout, bdError_def]
  dsimp only [bdScale]
  field_simp [hv_ne, hk_ne, hvk_ne, hexp_ne]
  ring

private lemma sum_bdMechanism_mul_bdEstimator1 {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) (x' x : Fin v) :
    (∑ y : BlockOf E, bdMechanism E b r ε x' y * bdEstimator1 E k ε y x) =
      pointMass v x' x := by
  have hv2 : 2 ≤ v := by omega
  have hv1 : 1 ≤ v := by omega
  have hr1 : 1 ≤ r := h.one_le_replication hb hk1
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (v : ℝ) := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk_pos : (0 : ℝ) < (v : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hvk_ne : (v : ℝ) - (k : ℝ) ≠ 0 := hvk_pos.ne'
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hexp_ne : Real.exp ε - 1 ≠ 0 := hexp_pos.ne'
  have hK_pos : 0 < (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hK_ne : (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) ≠ 0 := hK_pos.ne'
  have hbk : (b : ℝ) * (k : ℝ) = (v : ℝ) * (r : ℝ) := by
    exact_mod_cast h.blocks_mul_blockSize_eq
  have hden_sub :
      (r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ) =
        (r : ℝ) * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) / (k : ℝ) := by
    rw [eq_div_iff hk_ne]
    linear_combination hbk
  have hmech := isMechanism_bdMechanism h hv1 hb ε
  have hshift :
      (∑ y : BlockOf E, bdMechanism E b r ε x' y * bdEstimator1 E k ε y x) =
        1 / (v : ℝ) +
          ∑ y : BlockOf E,
            bdMechanism E b r ε x' y * (bdEstimator1 E k ε y x - 1 / (v : ℝ)) := by
    have hlin : ∀ y : BlockOf E,
        bdMechanism E b r ε x' y * bdEstimator1 E k ε y x =
          bdMechanism E b r ε x' y * (1 / (v : ℝ)) +
            bdMechanism E b r ε x' y * (bdEstimator1 E k ε y x - 1 / (v : ℝ)) := by
      intro y; ring
    simp_rw [hlin]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmech.sum_eq_one x', one_mul]
  rw [hshift]
  simp_rw [bdEstimator1_sub_inv_eq E hk1 hkv hε, bdMechanism_apply]
  let g : Finset (Fin v) → ℝ := fun e ↦
    if x ∈ e then bdScale v k ε / (k : ℝ) else -bdScale v k ε / ((v : ℝ) - (k : ℝ))
  have hsum_block :
      (∑ y : BlockOf E,
          ((if x' ∈ y.val then Real.exp ε else 1) /
            ((r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ))) * g y.val) =
        (∑ e ∈ E, (if x' ∈ e then Real.exp ε else 1) * g e) /
          ((r : ℝ) * Real.exp ε + (b : ℝ) - (r : ℝ)) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [sum_blockOf E (fun e ↦ (if x' ∈ e then Real.exp ε else 1) * g e)]
  rw [hsum_block]
  have hsplit_e : ∀ e : Finset (Fin v),
      (if x' ∈ e then Real.exp ε else 1) * g e =
        g e + (Real.exp ε - 1) * (if x' ∈ e then g e else 0) := by
    intro e
    split_ifs <;> ring
  simp_rw [hsplit_e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hsum_g : (∑ e ∈ E, g e) = 0 := by
    have hpart := Finset.sum_filter_add_sum_filter_not E (x ∈ ·) g
    rw [← hpart]
    have hin : (∑ e ∈ E.filter (x ∈ ·), g e) = (r : ℝ) * (bdScale v k ε / (k : ℝ)) := by
      have hc : ∀ e ∈ E.filter (x ∈ ·), g e = bdScale v k ε / (k : ℝ) := by
        intro e he
        simp [g, (Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, h.card_filter_mem_eq x, nsmul_eq_mul]
    have hout : (∑ e ∈ E.filter (fun e ↦ x ∉ e), g e) =
        ((b : ℝ) - (r : ℝ)) * (-bdScale v k ε / ((v : ℝ) - (k : ℝ))) := by
      have hc : ∀ e ∈ E.filter (fun e ↦ x ∉ e),
          g e = -bdScale v k ε / ((v : ℝ) - (k : ℝ)) := by
        intro e he
        simp [g, (Finset.mem_filter.mp he).2]
      have hcard_not : (E.filter (fun e ↦ x ∉ e)).card = b - r := by
        rw [card_filter_not_eq E (x ∈ ·), h.card_eq, h.card_filter_mem_eq x]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_not, nsmul_eq_mul,
        Nat.cast_sub (h.replication_le_blocks hv1)]
    rw [hin, hout]
    field_simp [hk_ne, hvk_ne]
    linear_combination -bdScale v k ε * hbk
  rw [hsum_g, zero_add, hden_sub]
  rcases eq_or_ne x' x with rfl | hne
  · have hfilt_same :
        (∑ e ∈ E.filter (x' ∈ ·), g e) = (r : ℝ) * (bdScale v k ε / (k : ℝ)) := by
      have hc : ∀ e ∈ E.filter (x' ∈ ·), g e = bdScale v k ε / (k : ℝ) := by
        intro e he
        simp [g, (Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, h.card_filter_mem_eq x', nsmul_eq_mul]
    rw [hfilt_same, pointMass_self]
    dsimp only [bdScale]
    generalize (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) = K at hK_ne ⊢
    field_simp [hv_ne, hk_ne, hr_ne, hexp_ne, hK_ne]
    ring
  · have hfilt_diff :
        (∑ e ∈ E.filter (x' ∈ ·), g e) =
          (lam : ℝ) * (bdScale v k ε / (k : ℝ)) +
            ((r : ℝ) - (lam : ℝ)) * (-bdScale v k ε / ((v : ℝ) - (k : ℝ))) := by
      let F := E.filter (x' ∈ ·)
      have hpart := Finset.sum_filter_add_sum_filter_not F (x ∈ ·) g
      rw [← hpart]
      have hf_eq : F.filter (x ∈ ·) = E.filter (fun e ↦ x' ∈ e ∧ x ∈ e) := by
        ext e
        simp [F, and_assoc]
      have hin : (∑ e ∈ F.filter (x ∈ ·), g e) = (lam : ℝ) * (bdScale v k ε / (k : ℝ)) := by
        have hc : ∀ e ∈ F.filter (x ∈ ·), g e = bdScale v k ε / (k : ℝ) := by
          intro e he
          simp [g, (Finset.mem_filter.mp he).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hf_eq, h.card_filter_pair_eq hne,
          nsmul_eq_mul]
      have hout : (∑ e ∈ F.filter (fun e ↦ x ∉ e), g e) =
          ((r : ℝ) - (lam : ℝ)) * (-bdScale v k ε / ((v : ℝ) - (k : ℝ))) := by
        have hc : ∀ e ∈ F.filter (fun e ↦ x ∉ e),
            g e = -bdScale v k ε / ((v : ℝ) - (k : ℝ)) := by
          intro e he
          simp [g, (Finset.mem_filter.mp he).2]
        have hcard_not : (F.filter (fun e ↦ x ∉ e)).card = r - lam := by
          rw [card_filter_not_eq F (x ∈ ·), h.card_filter_mem_eq x', hf_eq,
            h.card_filter_pair_eq hne]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_not, nsmul_eq_mul,
          Nat.cast_sub (h.pairCount_le_replication hv2)]
      rw [hin, hout]
    have hrel_nat := h.replication_mul_pred_eq hv1
    have hrel_real : (r : ℝ) * ((k : ℝ) - 1) = (lam : ℝ) * ((v : ℝ) - 1) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hrel_nat
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hv1, Nat.cast_one] at hcast
    have hlam_eq : (lam : ℝ) = (r : ℝ) * ((k : ℝ) - 1) / ((v : ℝ) - 1) := by
      rw [eq_div_iff hv1_ne]
      linarith
    rw [hfilt_diff, hlam_eq, pointMass_of_ne v hne]
    dsimp only [bdScale]
    generalize (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) = K at hK_ne ⊢
    field_simp [hv_ne, hv1_ne, hk_ne, hr_ne, hvk_ne, hexp_ne, hK_ne]
    ring

/-- For any incomplete $(v, b, r, k, \lambda)$-block design ($1 \le b$, $1 \le k < v$) and
$\epsilon > 0$, `bdEstimator1 E k ε` is an unbiased $1$-sample estimator for
`bdMechanism E b r ε`. -/
theorem isUnbiasedEstimator1_bdEstimator1 {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedEstimator1 (bdMechanism E b r ε) (bdEstimator1 E k ε) := by
  rw [isUnbiasedEstimator1_iff]
  intro P _ x
  calc
    (∑ y : BlockOf E, outputMarginal (bdMechanism E b r ε) P y * bdEstimator1 E k ε y x)
      = ∑ y : BlockOf E, (∑ x' : Fin v, P x' * bdMechanism E b r ε x' y) *
          bdEstimator1 E k ε y x := by simp_rw [outputMarginal_apply]
    _ = ∑ x' : Fin v, P x' *
          ∑ y : BlockOf E, bdMechanism E b r ε x' y * bdEstimator1 E k ε y x := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ ↦ (Finset.mul_sum _ _ _).symm)
    _ = ∑ x' : Fin v, P x' * pointMass v x' x := by
          refine Finset.sum_congr rfl (fun x' _ ↦ ?_)
          rw [sum_bdMechanism_mul_bdEstimator1 h hb hk1 hkv hε x' x]
    _ = P x := by
          simp [pointMass_apply]

/-- Pointwise $1$-sample MSE of the block design scheme $(Q, \hat{P})$: for every
$P \in \Delta_v$, $R_1(Q, \hat{P}_1; P) = R^{\mathrm{BD}}(v, k, \epsilon) + \frac{1}{v} -
\sum_{x=1}^v P_x^2$. -/
theorem mseAt_bdMechanism_one_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) {P : Fin v → ℝ} (hP : P ∈ probSimplex v) :
    mseAt (bdMechanism E b r ε) (bdEstimator E k ε 1) P =
      bdError v k ε + 1 / (v : ℝ) - ∑ x : Fin v, (P x) ^ 2 := by
  have hv1 : 1 ≤ v := by omega
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ : IsMechanism (bdMechanism E b r ε) := isMechanism_bdMechanism h hv1 hb ε
  have hunb : IsUnbiasedEstimator1 (bdMechanism E b r ε) (bdEstimator1 E k ε) :=
    isUnbiasedEstimator1_bdEstimator1 h hb hk1 hkv hε
  have hunb_apply := isUnbiasedEstimator1_iff.mp hunb P hP
  have hsum_marg : ∑ y : BlockOf E, outputMarginal (bdMechanism E b r ε) P y = 1 :=
    sum_outputMarginal_eq_one hQ hP
  rw [bdEstimator_def, mseAt_empAvgEstimator_one]
  let u : ℝ := 1 / (v : ℝ)
  have hdecomp : ∀ y : BlockOf E,
      outputMarginal (bdMechanism E b r ε) P y *
          ∑ x : Fin v, (bdEstimator1 E k ε y x - P x) ^ 2 =
        outputMarginal (bdMechanism E b r ε) P y * bdError v k ε -
          ∑ x : Fin v,
            (2 * (P x - u) *
                (outputMarginal (bdMechanism E b r ε) P y * bdEstimator1 E k ε y x -
                  outputMarginal (bdMechanism E b r ε) P y * u) -
              outputMarginal (bdMechanism E b r ε) P y * (P x - u) ^ 2) := by
    intro y
    rw [← sum_bdEstimator1_sub_inv_sq h hk1 hkv hε y]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    dsimp only [u]
    ring
  simp_rw [hdecomp]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_marg, one_mul, Finset.sum_comm]
  have hcross :
      (∑ x : Fin v, ∑ y : BlockOf E,
          (2 * (P x - u) *
              (outputMarginal (bdMechanism E b r ε) P y * bdEstimator1 E k ε y x -
                outputMarginal (bdMechanism E b r ε) P y * u) -
            outputMarginal (bdMechanism E b r ε) P y * (P x - u) ^ 2)) =
        ∑ x : Fin v, (P x - u) ^ 2 := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hunb_apply x, hsum_marg]
    ring
  have hcenter : (∑ x : Fin v, (P x - u) ^ 2) = (∑ x : Fin v, (P x) ^ 2) - 1 / (v : ℝ) := by
    have hexp : ∀ x : Fin v, (P x - u) ^ 2 = (P x) ^ 2 - 2 * u * P x + u ^ 2 :=
      fun x ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.sum_eq_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [u]
    field_simp [hv_ne]
    ring
  rw [hcross, hcenter]
  ring

private lemma worstCaseMSE_bdMechanism_one_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    worstCaseMSE (bdMechanism E b r ε) (bdEstimator E k ε 1) = bdError v k ε := by
  have hv1 : 1 ≤ v := by omega
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ : IsMechanism (bdMechanism E b r ε) := isMechanism_bdMechanism h hv1 hb ε
  let Punif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
  have hPunif : Punif ∈ probSimplex v := by
    rw [mem_probSimplex_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [Punif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hv_ne
  have hPunif_mse : mseAt (bdMechanism E b r ε) (bdEstimator E k ε 1) Punif = bdError v k ε := by
    rw [mseAt_bdMechanism_one_eq h hb hk1 hkv hε hPunif]
    simp only [Punif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hv_ne]
    ring
  refine le_antisymm ?_ ?_
  · rw [worstCaseMSE_def]
    refine csSup_le ⟨_, Punif, hPunif, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [mseAt_bdMechanism_one_eq h hb hk1 hkv hε hP]
    have hcs : 0 ≤ ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 :=
      Finset.sum_nonneg (fun x _ ↦ sq_nonneg _)
    have hexp : (∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2) =
        (∑ x : Fin v, (P x) ^ 2) - 1 / (v : ℝ) := by
      have hterm : ∀ x : Fin v,
          (P x - 1 / (v : ℝ)) ^ 2 =
            (P x) ^ 2 - (2 / (v : ℝ)) * P x + (1 / (v : ℝ)) ^ 2 :=
        fun x ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.sum_eq_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hv_ne]
      ring
    linarith
  · rw [← hPunif_mse]
    exact le_worstCaseMSE hQ (bdEstimator E k ε 1) hPunif

/-- For any incomplete $(v, b, r, k, \lambda)$-block design ($1 \le b$, $1 \le k < v$),
$\epsilon > 0$, and $1 \le n$, the worst-case $n$-sample MSE of the block design scheme equals
$R^{\mathrm{BD}}(v, k, \epsilon) / n$. -/
theorem worstCaseMSE_bdMechanism_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseMSE (bdMechanism E b r ε) (bdEstimator E k ε n) = bdError v k ε / (n : ℝ) := by
  have hv1 : 1 ≤ v := by omega
  have hQ : IsMechanism (bdMechanism E b r ε) := isMechanism_bdMechanism h hv1 hb ε
  have hunb : IsUnbiasedEstimator1 (bdMechanism E b r ε) (bdEstimator1 E k ε) :=
    isUnbiasedEstimator1_bdEstimator1 h hb hk1 hkv hε
  rw [bdEstimator_def, worstCaseMSE_empAvgEstimator_eq_div hQ hunb hn, ← bdEstimator_def,
    worstCaseMSE_bdMechanism_one_eq h hb hk1 hkv hε]

/-- Asymptotic estimation error of the $(v, b, r, k, \lambda, \epsilon)$-block design scheme: for
any incomplete block design ($1 \le b$, $1 \le k < v$) and $\epsilon > 0$,
$R(Q, \hat{P}) = R^{\mathrm{BD}}(v, k, \epsilon)$. -/
theorem asymptoticError_bdMechanism_eq {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (h : IsBlockDesign v b r k lam E) (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) :
    asymptoticError (bdMechanism E b r ε) (bdEstimator E k ε) =
      ENNReal.ofReal (bdError v k ε) := by
  have hv1 : 1 ≤ v := by omega
  have hQ : IsMechanism (bdMechanism E b r ε) := isMechanism_bdMechanism h hv1 hb ε
  have hunb : IsUnbiasedEstimator1 (bdMechanism E b r ε) (bdEstimator1 E k ε) :=
    isUnbiasedEstimator1_bdEstimator1 h hb hk1 hkv hε
  have heq : bdEstimator E k ε = empAvgEstimator (bdEstimator1 E k ε) := by rfl
  rw [heq, asymptoticError_empAvgEstimator_eq hQ hunb, ← bdEstimator_def,
    worstCaseMSE_bdMechanism_one_eq h hb hk1 hkv hε]

end Papers.arxiv_2509_24173
