module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2506_03688.LinearDuality

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2506_03688.QuadraticCharacterSum

/-!
# Irredundant Orthogonal Arrays from MDS and Generalized Reed–Solomon Codes

This module formalizes Section 3.5 (`\label{063}`, `\label{083}`) and Section 3.6 (Corollary 1 and
Corollary 2) of Maryam Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays*
(`arXiv:2506.03688v1`), on `TauCeti.IsMDS`, `TauCeti.grsCode`, and `TauCeti.reedSolomonCode`.

## Main declarations

* `Papers.«arxiv-2506.03688».isOA_of_isMDS`,
  `Papers.«arxiv-2506.03688».isOA_euclideanDual_of_isMDS`,
  `Papers.«arxiv-2506.03688».isIrredundantOA_iff_of_isMDS`,
  `Papers.«arxiv-2506.03688».isIrredundantOA_euclideanDual_iff_of_isMDS`: orthogonal array and
  irredundancy criteria for an MDS linear code and its Euclidean dual (Theorem 7).
* `Papers.«arxiv-2506.03688».isIrredundantOA_of_isMDS_of_isSelfDual`: every MDS self-dual
  `[n, n / 2, n / 2 + 1]_q` code forms an `IrOA(q ^ (n / 2), n, q, n / 2)` (Theorem 8).
* `Papers.«arxiv-2506.03688».grsCode_isIrredundantOA`,
  `Papers.«arxiv-2506.03688».euclideanDual_grsCode_isIrredundantOA`: irredundancy of generalized
  Reed–Solomon codes `GRS_k(a, v)` when `2 * k ≤ n` and of their duals `GRS_k(a, v)⊥` when
  `n ≤ 2 * k` (Corollary 1).
* `Papers.«arxiv-2506.03688».not_isSelfDual_grsCode_gf4_counterexample`: concrete counterexample
  over `GF 4` showing that Corollary 2 requires existential quantification over `(a, v)` and
  `k = n / 2`.
* `Papers.«arxiv-2506.03688».grsCode_isIrredundantOA_of_isSquare_grsNodalUnit`,
  `Papers.«arxiv-2506.03688».exists_grsCode_isIrredundantOA_of_even_card`,
  `Papers.«arxiv-2506.03688».exists_grsCode_isIrredundantOA_of_mod_four_eq_one`: repaired
  existence of MDS self-dual GRS irredundant orthogonal arrays `IrOA(q ^ (n / 2), n, q, n / 2)`
  under the square-nodal-weight criterion, for even `q`, and for `q ≡ 1 (mod 4)` with
  `q ≥ 4 ^ n * n ^ 2` (Corollary 2).

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * `\label{063}`: `Papers.«arxiv-2506.03688».isOA_of_isMDS`,
    `Papers.«arxiv-2506.03688».isOA_euclideanDual_of_isMDS`,
    `Papers.«arxiv-2506.03688».isIrredundantOA_iff_of_isMDS`,
    `Papers.«arxiv-2506.03688».isIrredundantOA_euclideanDual_iff_of_isMDS`.
  * `\label{083}`: `Papers.«arxiv-2506.03688».isIrredundantOA_of_isMDS_of_isSelfDual`.
  * Section 3.6, Corollary 1: `Papers.«arxiv-2506.03688».grsCode_isIrredundantOA`,
    `Papers.«arxiv-2506.03688».euclideanDual_grsCode_isIrredundantOA`.
  * Section 3.6, Corollary 2: `Papers.«arxiv-2506.03688».not_isSelfDual_grsCode_gf4_counterexample`,
    `Papers.«arxiv-2506.03688».grsCode_isIrredundantOA_of_isSquare_grsNodalUnit`,
    `Papers.«arxiv-2506.03688».exists_grsCode_isIrredundantOA_of_even_card`,
    `Papers.«arxiv-2506.03688».exists_grsCode_isIrredundantOA_of_mod_four_eq_one`.

## Formalization notes

* Section 3.6, Corollary 2 (`arXiv:2506.03688v1`, lines 391–400): states that for even `n ≤ q`
  with `q` even or `q ≡ 1 (mod 4)` and `q ≥ 4 ^ n * n ^ 2`, `GRS_k(a, v)` is an
  `IrOA(q ^ (n / 2), n, q, n / 2)`, omitting `k = n / 2` and the existential quantifier over the
  evaluation points `a` and column multipliers `v`. Formalized with the repaired existential
  statement and a counterexample on `Fin 2 → GaloisField 2 2`.
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Function Module Set Submodule TauCeti

private lemma euclideanDual_ne_bot_of_ne_top {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} (htop : C ≠ ⊤) :
    C.euclideanDual ≠ ⊥ := by
  intro hbot
  apply htop
  simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
    congrArg Submodule.euclideanDual hbot

section MDSCodesNoCard

variable {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]

/-- **Theorem 7(1) (`\label{063}`)**: Every proper nonzero MDS linear code `C` of length `n` and
dimension `k` over `F` (`q = Fintype.card F`) forms an `OA(q ^ k, n, q, k)` with minimum Hamming
distance `d = n - k + 1`. -/
theorem isOA_of_isMDS {C : LinearCode F ι} (hmds : IsMDS C) (htop : C ≠ ⊤) :
    IsOA (C : Set (ι → F)) (Module.finrank F C) 1 ∧
      (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C + 1 := by
  classical
  have _ := Fintype.ofFinite F
  have hdual_mds : IsMDS C.euclideanDual := (isMDS_iff_isMDS_euclideanDual hmds.ne_bot htop).mp hmds
  have hdual_ne : C.euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top htop
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hd_dual : (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C + 1 := by
    rw [hdual_mds.hammingMinDist_eq]
    omega
  have hoa := isOA_linearCode_of_euclideanDual_ne_bot hdual_ne
  dsimp only at hoa
  rw [hd_dual, Nat.add_sub_cancel, Nat.sub_self, pow_zero] at hoa
  exact ⟨hoa, hmds.hammingMinDist_eq⟩

/-- **Theorem 7(2) (`\label{063}`)**: The Euclidean dual `C.euclideanDual` of a proper nonzero MDS
linear code `C` forms an `OA(q ^ (n - k), n, q, n - k)` with minimum Hamming distance
`d⊥ = k + 1`. -/
theorem isOA_euclideanDual_of_isMDS {C : LinearCode F ι} (hmds : IsMDS C) (htop : C ≠ ⊤) :
    IsOA (C.euclideanDual : Set (ι → F)) (Fintype.card ι - Module.finrank F C) 1 ∧
      (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C + 1 := by
  have hdual_mds : IsMDS C.euclideanDual := (isMDS_iff_isMDS_euclideanDual hmds.ne_bot htop).mp hmds
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    omega
  have h := isOA_of_isMDS hdual_mds (by
    intro hdt
    apply hmds.ne_bot
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_top_eq_bot] using
      congrArg Submodule.euclideanDual hdt)
  rw [hdual_dim] at h
  have hd_dual := h.2
  have hd_mds := hmds.hammingMinDist_eq
  refine ⟨h.1, ?_⟩
  omega

/-- **Theorem 7(3) (`\label{063}`)**: A proper nonzero MDS linear code `C` of length `n` and
dimension `k` is an irredundant orthogonal array `IrOA(q ^ k, n, q, k)` if and only if
`2 * k ≤ n`. -/
theorem isIrredundantOA_iff_of_isMDS {C : LinearCode F ι} (hmds : IsMDS C) (htop : C ≠ ⊤) :
    IsIrredundantOA (C : Set (ι → F)) (Module.finrank F C) 1 ↔
      2 * Module.finrank F C ≤ Fintype.card ι := by
  have ⟨hoa, hd⟩ := isOA_of_isMDS hmds htop
  have hnt : (C : Set (ι → F)).Nontrivial := by
    rw [Set.nontrivial_iff_exists_ne (x := (0 : ι → F)) C.zero_mem]
    obtain ⟨x, hxC, hx0⟩ := (Submodule.ne_bot_iff _).mp hmds.ne_bot
    exact ⟨x, hxC, hx0⟩
  rw [hoa.isIrredundantOA_iff_succ_le_hammingMinDist hnt, hd]
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  omega

/-- **Theorem 7(4) (`\label{063}`)**: The Euclidean dual `C.euclideanDual` of a proper nonzero MDS
linear code `C` of length `n` and dimension `k` is an irredundant orthogonal array
`IrOA(q ^ (n - k), n, q, n - k)` if and only if `n ≤ 2 * k`. -/
theorem isIrredundantOA_euclideanDual_iff_of_isMDS {C : LinearCode F ι} (hmds : IsMDS C)
    (htop : C ≠ ⊤) :
    IsIrredundantOA (C.euclideanDual : Set (ι → F)) (Fintype.card ι - Module.finrank F C) 1 ↔
      Fintype.card ι ≤ 2 * Module.finrank F C := by
  have ⟨hoa, hdDual⟩ := isOA_euclideanDual_of_isMDS hmds htop
  have hdual_ne : C.euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top htop
  have hnt : (C.euclideanDual : Set (ι → F)).Nontrivial := by
    rw [Set.nontrivial_iff_exists_ne (x := (0 : ι → F)) C.euclideanDual.zero_mem]
    obtain ⟨x, hxC, hx0⟩ := (Submodule.ne_bot_iff _).mp hdual_ne
    exact ⟨x, hxC, hx0⟩
  rw [hoa.isIrredundantOA_iff_succ_le_hammingMinDist hnt, hdDual]
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  omega

end MDSCodesNoCard

section MDSCodes

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- **Theorem 8 (`\label{083}`)**: Every MDS Euclidean self-dual `[n, n / 2, n / 2 + 1]_q` linear
code `C` forms an `IrOA(q ^ (n / 2), n, q, n / 2)` with cardinality `q ^ (n / 2)`. -/
theorem isIrredundantOA_of_isMDS_of_isSelfDual [Nonempty ι] {C : LinearCode F ι}
    (hmds : IsMDS C) (hsd : C.IsSelfDual) :
    Nat.card (C : Set (ι → F)) = Fintype.card F ^ (Fintype.card ι / 2) ∧
      IsIrredundantOA (C : Set (ι → F)) (Fintype.card ι / 2) 1 := by
  have h2k : 2 * Module.finrank F C = Fintype.card ι := hsd.two_mul_finrank_eq_card
  have hk_eq : Module.finrank F C = Fintype.card ι / 2 := by omega
  have htop : C ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h2k
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hirr := (isIrredundantOA_iff_of_isMDS hmds htop).mpr (by omega)
  rw [hk_eq] at hirr
  have hcard : Nat.card (C : Set (ι → F)) = Fintype.card F ^ (Fintype.card ι / 2) := by
    change Nat.card C = Fintype.card F ^ (Fintype.card ι / 2)
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hk_eq]
  exact ⟨hcard, hirr⟩

end MDSCodes

section GeneralizedReedSolomon

private lemma grsCode_ne_top_of_lt {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k < Fintype.card ι) : grsCode α v k ≠ ⊤ := by
  intro htop
  have hdim := finrank_grsCode hα v hk.le
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  omega

/-- **Section 3.6, Corollary 1(1)**: For `1 ≤ k`, `2 * k ≤ n`, `n ≤ q`, and injective evaluation
points `α : ι → F` with nonzero multipliers `v : ι → Fˣ`, the generalized Reed–Solomon code
`grsCode α v k` is an `IrOA(q ^ k, n, q, k)`. -/
theorem grsCode_isIrredundantOA {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card ι) :
    Nat.card (grsCode α v k : Set (ι → F)) = Fintype.card F ^ k ∧
      IsIrredundantOA (grsCode α v k : Set (ι → F)) k 1 := by
  classical
  have hk_lt : k < Fintype.card ι := by omega
  have hmds : IsMDS (grsCode α v k) := isMDS_grsCode hα v hk1 hk_lt.le
  have htop : grsCode α v k ≠ ⊤ := grsCode_ne_top_of_lt hα v hk_lt
  have hirr := (isIrredundantOA_iff_of_isMDS hmds htop).mpr (by
    rw [finrank_grsCode hα v hk_lt.le]; exact h2k)
  rw [finrank_grsCode hα v hk_lt.le] at hirr
  have hcard : Nat.card (grsCode α v k : Set (ι → F)) = Fintype.card F ^ k := by
    change Nat.card (grsCode α v k) = Fintype.card F ^ k
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
      finrank_grsCode hα v hk_lt.le]
  exact ⟨hcard, hirr⟩

/-- **Section 3.6, Corollary 1(2)**: For `1 ≤ k < n ≤ q` with `n ≤ 2 * k`, the Euclidean dual
`(grsCode α v k).euclideanDual` is an `IrOA(q ^ (n - k), n, q, n - k)`. -/
theorem euclideanDual_grsCode_isIrredundantOA {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < Fintype.card ι) (h2k : Fintype.card ι ≤ 2 * k) :
    Nat.card ((grsCode α v k).euclideanDual : Set (ι → F)) =
        Fintype.card F ^ (Fintype.card ι - k) ∧
      IsIrredundantOA ((grsCode α v k).euclideanDual : Set (ι → F))
        (Fintype.card ι - k) 1 := by
  classical
  have hmds : IsMDS (grsCode α v k) := isMDS_grsCode hα v hk1 hk_lt.le
  have htop : grsCode α v k ≠ ⊤ := grsCode_ne_top_of_lt hα v hk_lt
  have hirr := (isIrredundantOA_euclideanDual_iff_of_isMDS hmds htop).mpr (by
    rw [finrank_grsCode hα v hk_lt.le]; exact h2k)
  rw [finrank_grsCode hα v hk_lt.le] at hirr
  have hcard : Nat.card ((grsCode α v k).euclideanDual : Set (ι → F)) =
      Fintype.card F ^ (Fintype.card ι - k) := by
    change Nat.card (grsCode α v k).euclideanDual = Fintype.card F ^ (Fintype.card ι - k)
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    have hdim := Submodule.finrank_add_finrank_euclideanDual (grsCode α v k)
    rw [finrank_grsCode hα v hk_lt.le] at hdim
    have hdual_dim :
        Module.finrank F (grsCode α v k).euclideanDual = Fintype.card ι - k := by omega
    rw [hdual_dim]
  exact ⟨hcard, hirr⟩

/-- **Counterexample to unquantified Corollary 2**: Over `GF(4) = GaloisField 2 2` (`q = 4` even)
with `n = 2 ≤ 4` and `k = n / 2 = 1`, taking `α = ![0, 1]` and `v = ![1, w]` where `w ∉ {0, 1}`
yields a GRS code `grsCode α v 1` that is NOT Euclidean self-dual (`1 + w ^ 2 ≠ 0`). -/
theorem not_isSelfDual_grsCode_gf4_counterexample :
    ∃ (α : Fin 2 → GaloisField 2 2) (v : Fin 2 → (GaloisField 2 2)ˣ),
      Function.Injective α ∧ ¬ (grsCode α v 1).IsSelfDual := by
  classical
  have _ := Fintype.ofFinite (GaloisField 2 2)
  have hcardK : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by omega)
  have hex_w : ∃ w : GaloisField 2 2, w ≠ 0 ∧ w ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := by
      intro x _
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [hall x hx0]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, hcardK] at hle
    have h2 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hw0, hw1⟩ := hex_w
  let α : Fin 2 → GaloisField 2 2 := ![0, 1]
  let v : Fin 2 → (GaloisField 2 2)ˣ := ![1, Units.mk0 w hw0]
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  refine ⟨α, v, hα, fun hsd ↦ ?_⟩
  let c : Fin 2 → GaloisField 2 2 :=
    grsEvalLinearMap α v 1 ⟨1, by simp [Polynomial.mem_degreeLT]⟩
  have hc_mem : c ∈ grsCode α v 1 := by
    rw [grsCode_def]
    exact LinearMap.mem_range_self _ _
  have hc_dual : c ∈ (grsCode α v 1).euclideanDual := by
    rwa [← hsd.euclideanDual_eq] at hc_mem
  have hdot := Submodule.mem_euclideanDual.mp hc_dual c hc_mem
  have hdot_eq : c ⬝ᵥ c = 1 + w ^ 2 := by
    simp [c, dotProduct, Fin.sum_univ_two, α, v, sq]
  have hsq_eq : (w + 1) ^ 2 = w ^ 2 + 1 := by
    have htwo : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
    calc
      (w + 1) ^ 2 = w ^ 2 + 2 * w + 1 := by ring
      _ = w ^ 2 + 0 * w + 1 := by rw [htwo]
      _ = w ^ 2 + 1 := by ring
  have hw_add1 : w + 1 ≠ 0 := by
    intro h0
    have htwo : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
    have hw_eq : w = 1 := by
      calc
        w = w + 1 + 1 := by
          have : (1 : GaloisField 2 2) + 1 = 2 := one_add_one_eq_two
          rw [add_assoc, this, htwo, add_zero]
        _ = 0 + 1 := by rw [h0]
        _ = 1 := zero_add 1
    exact hw1 hw_eq
  rw [hdot_eq, add_comm, ← hsq_eq, sq_eq_zero_iff] at hdot
  exact hw_add1 hdot

section CorollaryTwo

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Section 3.6, Corollary 2 (square-nodal-weight construction)**: Whenever `n` is even
(`2 ≤ n`), `α : Fin n → F` is injective, and every barycentric nodal unit `grsNodalUnit hα i`
is a square in `Fˣ` (which holds unconditionally in characteristic `2` and, by Jin–Xing 2016
Theorem 3.2, for suitable `α` when `q ≡ 1 (mod 4)` and `q ≥ 4 ^ n * n ^ 2`), there exist
column multipliers `v : Fin n → Fˣ` such that `grsCode α v (n / 2)` is MDS self-dual and hence
forms an `IrOA(q ^ (n / 2), n, q, n / 2)`. -/
theorem grsCode_isIrredundantOA_of_isSquare_grsNodalUnit
    {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α)
    (hsq : ∀ i : Fin n, IsSquare (grsNodalUnit hα i)) :
    ∃ v : Fin n → Fˣ,
      IsMDS (grsCode α v (n / 2)) ∧
        (grsCode α v (n / 2)).IsSelfDual ∧
        Nat.card (grsCode α v (n / 2) : Set (Fin n → F)) = Fintype.card F ^ (n / 2) ∧
        IsIrredundantOA (grsCode α v (n / 2) : Set (Fin n → F)) (n / 2) 1 := by
  choose v hv using hsq
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h2n : 2 * (n / 2) = n := by
    obtain ⟨m, rfl⟩ := hn_even
    omega
  have hk1 : 1 ≤ n / 2 := by omega
  have hkn : n / 2 ≤ Fintype.card (Fin n) := by simp; omega
  have hmds : IsMDS (grsCode α v (n / 2)) := isMDS_grsCode hα v hk1 hkn
  have hmult : grsDualMultiplier hα v = v := by
    ext i
    rw [grsDualMultiplier_def, hv i, ← mul_assoc, inv_mul_cancel, one_mul]
  have hsd : (grsCode α v (n / 2)).IsSelfDual := by
    rw [Submodule.isSelfDual_iff, euclideanDual_grsCode hα v hkn, Fintype.card_fin,
      show n - n / 2 = n / 2 by omega, hmult]
  have ⟨hcard, hirr⟩ := isIrredundantOA_of_isMDS_of_isSelfDual hmds hsd
  simp only [Fintype.card_fin] at hcard hirr
  exact ⟨v, hmds, hsd, hcard, hirr⟩

/-- **Section 3.6, Corollary 2(1) (even `q`, unconditional)**: When `Fintype.card F` is even, `n` is
even with `2 ≤ n ≤ Fintype.card F`, there exist distinct evaluation points `α : Fin n → F` and
non-zero multipliers `v : Fin n → Fˣ` such that `grsCode α v (n / 2)` is MDS self-dual and forms
an `IrOA(q ^ (n / 2), n, q, n / 2)`. -/
theorem exists_grsCode_isIrredundantOA_of_even_card
    (hq_even : Even (Fintype.card F)) {n : ℕ} (hn_even : Even n)
    (hn2 : 2 ≤ n) (hnq : n ≤ Fintype.card F) :
    ∃ (α : Fin n → F) (v : Fin n → Fˣ),
      Function.Injective α ∧
        IsMDS (grsCode α v (n / 2)) ∧
        (grsCode α v (n / 2)).IsSelfDual ∧
        Nat.card (grsCode α v (n / 2) : Set (Fin n → F)) = Fintype.card F ^ (n / 2) ∧
        IsIrredundantOA (grsCode α v (n / 2) : Set (Fin n → F)) (n / 2) 1 := by
  have hchar : ringChar F = 2 := by
    obtain ⟨p, hp_char, k, hp_prime, hcard⟩ := FiniteField.card' F
    have hdvd : 2 ∣ p ^ (k : ℕ) := even_iff_two_dvd.mp (hcard ▸ hq_even)
    have hp2 : p = 2 :=
      (Nat.Prime.even_iff hp_prime).mp (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hdvd))
    subst hp2
    exact ringChar.eq F 2
  have hcharP : CharP F 2 := ringChar.of_eq hchar
  let α : Fin n → F := fun i ↦ (Fintype.equivFin F).symm (Fin.castLE hnq i)
  have hα : Function.Injective α :=
    (Fintype.equivFin F).symm.injective.comp (Fin.castLE_injective hnq)
  have hsq : ∀ i : Fin n, IsSquare (grsNodalUnit hα i) := by
    intro i
    have hsurj : Function.Surjective (fun x : F ↦ x ^ 2) :=
      Finite.surjective_of_injective (frobenius_inj F 2)
    obtain ⟨y, hy⟩ := hsurj (grsNodalUnit hα i : F)
    have hy0 : y ≠ 0 := by
      intro h0
      subst h0
      simp only [zero_pow (show 2 ≠ 0 by omega)] at hy
      exact (grsNodalUnit hα i).ne_zero hy.symm
    refine ⟨Units.mk0 y hy0, Units.ext ?_⟩
    simpa [sq] using hy.symm
  obtain ⟨v, hmds, hsd, hcard, hirr⟩ :=
    grsCode_isIrredundantOA_of_isSquare_grsNodalUnit hn_even hn2 hα hsq
  exact ⟨α, v, hα, hmds, hsd, hcard, hirr⟩

end CorollaryTwo

section CorollaryTwoModFour

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
private lemma isSquare_finset_prod {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, IsSquare (f i)) : IsSquare (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Section 3.6, Corollary 2(2) (`q ≡ 1 (mod 4)`, `q ≥ 4 ^ n * n ^ 2`)**: When
`Fintype.card F % 4 = 1`, `n` is even with `2 ≤ n`, and `4 ^ n * n ^ 2 ≤ Fintype.card F`, there
exist distinct evaluation points `α : Fin n → F` and non-zero multipliers `v : Fin n → Fˣ` such
that `grsCode α v (n / 2)` is MDS self-dual and forms an `IrOA(q ^ (n / 2), n, q, n / 2)`. -/
theorem exists_grsCode_isIrredundantOA_of_mod_four_eq_one
    (hq4 : Fintype.card F % 4 = 1) {n : ℕ} (hn_even : Even n)
    (hn2 : 2 ≤ n) (hq_bound : 4 ^ n * n ^ 2 ≤ Fintype.card F) :
    ∃ (α : Fin n → F) (v : Fin n → Fˣ),
      Function.Injective α ∧
        IsMDS (grsCode α v (n / 2)) ∧
        (grsCode α v (n / 2)).IsSelfDual ∧
        Nat.card (grsCode α v (n / 2) : Set (Fin n → F)) = Fintype.card F ^ (n / 2) ∧
        IsIrredundantOA (grsCode α v (n / 2) : Set (Fin n → F)) (n / 2) 1 := by
  have hchar : ringChar F ≠ 2 := by
    intro h2
    obtain ⟨p, hp_char, k, hp_prime, hcard⟩ := FiniteField.card' F
    have hp2 : p = 2 := by
      have : p = ringChar F := (ringChar.eq F p).symm
      omega
    subst hp2
    have hdvd2 : 2 ∣ Fintype.card F := hcard ▸ dvd_pow_self 2 (PNat.ne_zero k)
    omega
  have hneg1_sq : IsSquare (-1 : F) :=
    FiniteField.isSquare_neg_one_iff.mpr (by omega)
  obtain ⟨α, hα_inj, hα_sq⟩ := exists_injective_pairwise_isSquare_sub hchar hq_bound n le_rfl
  have hsq_nodal : ∀ i : Fin n, IsSquare (grsNodalUnit hα_inj i) := by
    intro i
    have hval_sq : IsSquare ((grsNodalUnit hα_inj i : F)) := by
      rw [TauCeti.coe_grsNodalUnit]
      have hsplit : (Finset.univ.erase i) =
          (Finset.univ.filter fun j : Fin n ↦ j < i) ∪
            (Finset.univ.filter fun j : Fin n ↦ i < j) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j < i)
          (Finset.univ.filter fun j : Fin n ↦ i < j) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      rw [hsplit, Finset.prod_union hdisj]
      refine IsSquare.mul ?_ ?_
      · refine isSquare_finset_prod _ _ fun j hj ↦ ?_
        exact (hα_sq i j (Finset.mem_filter.mp hj).2).inv
      · refine isSquare_finset_prod _ _ fun j hj ↦ ?_
        have hlt : i < j := (Finset.mem_filter.mp hj).2
        rw [show α i - α j = (-1 : F) * (α j - α i) by ring]
        exact (hneg1_sq.mul (hα_sq j i hlt)).inv
    obtain ⟨y, hy⟩ := hval_sq
    have hy0 : y ≠ 0 := by
      intro h0
      subst h0
      simp only [mul_zero] at hy
      exact (grsNodalUnit hα_inj i).ne_zero hy
    refine ⟨Units.mk0 y hy0, Units.ext ?_⟩
    simpa [sq] using hy
  obtain ⟨v, hmds, hsd, hcard, hirr⟩ :=
    grsCode_isIrredundantOA_of_isSquare_grsNodalUnit hn_even hn2 hα_inj hsq_nodal
  exact ⟨α, v, hα_inj, hmds, hsd, hcard, hirr⟩

end CorollaryTwoModFour

end GeneralizedReedSolomon

end Papers.arxiv_2506_03688
