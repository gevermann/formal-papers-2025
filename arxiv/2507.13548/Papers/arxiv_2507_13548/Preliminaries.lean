module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Dubin, Noam Oz, Noga Ron-Zewi,
   "Efficient Decoding of Double-Circulant and Wozencraft Codes From Square-Root Errors",
   arXiv:2507.13548, https://arxiv.org/abs/2507.13548, DOI:
   https://doi.org/10.1109/tit.2026.3689757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicGenerator
public import PaperLib.InformationTheory.Coding.ReedMuller.Punctured
public import PaperLib.NumberTheory.Cyclotomic.ArtinPrimitiveRoot
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Preliminaries, Code Ensembles, Bounded-Distance Decoders, and Balanced Weight

This module formalizes Section 2 and the shared carrier and predicate
infrastructure (`IsBoundedDistDecoder`, `balancedWeight`, `IsBalancedCode`, `IsBlockBalancedCode`)
of Dubin–Oz–Ron-Zewi, *Efficient Decoding of Double-circulant and Wozencraft Codes from Square-root
Errors* (`arXiv:2507.13548`), built directly on `TauCeti.LinearCode`, `Submodule.euclideanDual`,
`Set.hammingMinDist`, `Matrix.circulant`, `TauCeti.IsCyclicCode`, `TauCeti.reedMullerCode`, and
`Nat.IsPrimitiveRootMod`:

1. **Prime-cyclotomic irreducibility over finite fields**: when $k$ is
   prime and $q = \lvert F \rvert$ is a primitive root modulo $k$, $p_k(X) = \sum_{i=0}^{k-1} X^i$
   is monic and irreducible over $F$.
2. **Column-generator presentations and parity-check duality**:
   `Papers.arxiv_2507_13548.IsColGeneratorMatrix` models column-span generator matrices
   $G \in F^{n \times k}$ ($\mathrm{Im}(G) = C$) and proves that $H$ is a parity-check matrix for
   $C$ iff $H^T$ is a column-generator matrix for $C^\perp$.
3. **Bounded-distance decoders (`Papers.arxiv_2507_13548.IsBoundedDistDecoder`)**: sound and
complete decoding
   within strict radius $r \in \mathbb{R}$, uniqueness, rejection outside radius $r$, and
   coordinate-equivalence transport (`Papers.arxiv_2507_13548.reindexDecoder`).
4. **Cyclic dual check polynomials, binary Reed–Muller codes, punctured RM cyclicity, and circulant
   multiplication**: reciprocal check-polynomial generation of $C^\perp$, binary RM
   distance $2^{m-r}$, Reed majority-logic bounded-distance decoding, Euclidean duality
   $\mathrm{RM}(r, m)^\perp = \mathrm{RM}(m - r - 1, m)$, Kasami–Lin–Peterson cyclicity of
   $\mathrm{RM}^*(r, m)$ from a multiplicative generator of $\mathbb{F}_{2^m}^\times$, and modular
   polynomial multiplication for circulant matrices.
5. **Block coordinates, systematic codes, $t$-circulant / double-circulant codes, and $t$-Weldon /
   Wozencraft codes**: computable block slicing and assembly on `Fin (t * k)` and `Fin (2 * k)`,
   stacked and systematic column-generator matrices, `tCirculantCode` / `doubleCirculantCode`
   (`IsTCirculantCode` / `IsDoubleCirculantCode`), and `tWeldonCode` / `wozencraftCode`
   (`IsTWeldonCode` / `IsWozencraftCode`), including finite-field extension-model independence.
6. **Balanced weight and $(t, d)$-balanced codes**: computable
   `balancedWeight`, `IsBalancedCode`, and `IsBlockBalancedCode`, together with binary and general
   Hamming-weight bounds and a concrete non-degenerate witness over $\mathbb{F}_2$ at $k = 3$.

## Main declarations

* **Prime-cyclotomic irreducibility**: `irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod`,
  `irreducible_sum_range_X_pow_of_card_eq`,
  `exists_finiteField_irreducible_sum_range_X_pow_of_isPrimePow`.
* **Column-generator & parity-check matrices**: `IsColGeneratorMatrix`,
  `isColGeneratorMatrix_iff_range_mulVecLin`, `mem_of_isColGeneratorMatrix_iff`,
  `finrank_of_isColGeneratorMatrix_of_linearIndependent`,
  `isParityCheckMatrix_iff_isColGeneratorMatrix_transpose_euclideanDual`.
* **Bounded-distance decoders**: `IsBoundedDistDecoder`, `reindexDecoder`,
  `IsBoundedDistDecoder.comp_equiv`, `IsBoundedDistDecoder.reindex`.
* **Cyclic duals, Reed–Muller, punctured RM, and circulants**: `cyclicDual_checkPoly_reverse`,
  `reedMullerCode_binary_distance_decode_dual`,
  `isBoundedDistDecoder_puncturedReedMullerDecodeReindex`,
  `isBoundedDistDecoder_shortenedReedMullerDecodeReindex`,
  `isCyclicCode_puncturedReedMuller_of_generator`,
  `circulant_mulVec_eq_polyToCodeword_of_firstCol`.
* **Block words, systematic, $t$-circulant, double-circulant, $t$-Weldon, and Wozencraft codes**:
  `blockSlice`, `ofBlocks`, `pairBlocks`, `fstBlock`, `sndBlock`, `stackColMatrix`,
  `systematicColMatrix`, `systematicCode`, `tCirculantGenMatrix`, `tCirculantCode`,
  `doubleCirculantCode`, `IsTCirculantCode`, `IsDoubleCirculantCode`, `tWeldonLinearMap`,
  `tWeldonCode`, `wozencraftCode`, `IsTWeldonCode`, `IsWozencraftCode`.
* **Balanced weight & witness**: `balancedWeight`, `IsBalancedCode`, `IsBlockBalancedCode`,
  `doubleCirculant_and_wozencraft_witness_zmod_two`.

## Source correspondence

* `main.tex` (`\label{sec:prelim}`, lines 99–204, and
  `\label{def:balanced_weight}`, lines 218–223):
  * `\label{prop:primitive}` (lines 112–114):
    `Papers.arxiv_2507_13548.irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod`,
    `Papers.arxiv_2507_13548.irreducible_sum_range_X_pow_of_card_eq`,
    `Papers.arxiv_2507_13548.exists_finiteField_irreducible_sum_range_X_pow_of_isPrimePow`.
  * Section 2.1 matrix presentations and dual codes (lines 129–132):
    `Papers.arxiv_2507_13548.IsColGeneratorMatrix`,
    `isParityCheckMatrix_iff_isColGeneratorMatrix_transpose_euclideanDual`.
  * `\label{fact:cyclic_dual}` (lines 147–149):
    `Papers.arxiv_2507_13548.cyclicDual_checkPoly_reverse`.
  * `\label{fact:rm}` (lines 156–158):
    `Papers.arxiv_2507_13548.isBoundedDistDecoder_reedMajorityDecode`,
    `Papers.arxiv_2507_13548.reedMullerCode_binary_distance_decode_dual`.
  * `\label{prop:prm}` (lines 162–166):
    `Papers.arxiv_2507_13548.zpowers_eq_top_iff_isPrimitiveRoot_two_pow_sub_one`,
    `Papers.arxiv_2507_13548.isPrimitiveRoot_card_zmod_two_of_generator`,
    `Papers.arxiv_2507_13548.isCyclicCode_puncturedReedMuller_of_generator`.
  * `\label{clm:circulant}` (lines 185–188):
    `Papers.arxiv_2507_13548.circulant_firstCol`,
    `Papers.arxiv_2507_13548.circulant_mulVec_eq_polyToCodeword_of_firstCol`.
  * $t$-circulant, double-circulant, $t$-Weldon, and Wozencraft codes (lines 191–203):
    `Papers.arxiv_2507_13548.tCirculantCode`, `Papers.arxiv_2507_13548.doubleCirculantCode`,
    `Papers.arxiv_2507_13548.IsTCirculantCode`,
    `Papers.arxiv_2507_13548.IsDoubleCirculantCode`, `Papers.arxiv_2507_13548.tWeldonCode`,
    `Papers.arxiv_2507_13548.wozencraftCode`,
    `Papers.arxiv_2507_13548.IsTWeldonCode`, `Papers.arxiv_2507_13548.IsWozencraftCode`.
  * `\label{def:balanced_weight}` (lines 218–223):
    `Papers.arxiv_2507_13548.balancedWeight`, `Papers.arxiv_2507_13548.IsBalancedCode`,
    `Papers.arxiv_2507_13548.IsBlockBalancedCode`.

## Formalization Notes

None in Section 2 or Definition 3.2.
(In the prose of `\label{prop:prm}`, line 165, $i = 0, 1, \dots, 2^m - 1$ denotes the $2^m - 1$
evaluation points $\varphi(\alpha^i)$ indexed by $i \in \{0, 1, \dots, 2^m - 2\}$, i.e.
`Fin (2 ^ m - 1)`.)
-/

@[expose] public section

open Finset Matrix Polynomial Submodule TauCeti Coding
open scoped BigOperators

namespace Papers.arxiv_2507_13548

/-! ### 1. Prime-Cyclotomic Irreducibility over Finite Fields -/

section PrimeCyclotomic
/-- Over any finite field $F$, if $k$ is prime and $\lvert F \rvert$ is a primitive root modulo
$k$, then $\sum_{i=0}^{k-1} X^i \in F[X]$ is monic and irreducible over $F$. -/
theorem irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    (∑ i ∈ Finset.range k, (X : F[X]) ^ i).Monic ∧
      Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i) :=
  ⟨Polynomial.monic_sum_range_X_pow hk.one_le,
    Polynomial.irreducible_sum_range_X_pow_of_isPrimitiveRootMod hk hprim⟩
/-- Explicit cardinality-$q$ form of prime-cyclotomic irreducibility: for a finite field $F$ with
$\lvert F \rvert = q$ and a prime $k$ such that $q$ is a primitive root modulo $k$, $q$ is a prime
power and $\sum_{i=0}^{k-1} X^i \in F[X]$ is monic and irreducible over $F$. -/
theorem irreducible_sum_range_X_pow_of_card_eq {F : Type*} [Field F] [Fintype F] {q k : ℕ}
    (hcard : Fintype.card F = q) (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod q k) :
    IsPrimePow q ∧ (∑ i ∈ Finset.range k, (X : F[X]) ^ i).Monic ∧
      Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i) :=
  ⟨hcard ▸ FiniteField.isPrimePow_card F,
    irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod hk (hcard.symm ▸ hprim)⟩
/-- Given a prime power $q$ and a prime $k$ such that $q$ is a primitive root modulo $k$, there
exists a finite field $F$ of cardinality $q$ over which $\sum_{i=0}^{k-1} X^i \in F[X]$ is monic
and irreducible. -/
theorem exists_finiteField_irreducible_sum_range_X_pow_of_isPrimePow {q : ℕ} (hq : IsPrimePow q)
    {k : ℕ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod q k) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = q ∧ (∑ i ∈ Finset.range k, (X : F[X]) ^ i).Monic ∧
        Irreducible (∑ i ∈ Finset.range k, (X : F[X]) ^ i) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p n hn.ne')
  exact ⟨GaloisField p n, inferInstance, inferInstance, hcard,
    irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod hk (hcard.symm ▸ hprim)⟩

end PrimeCyclotomic

/-! ### 2. Column-Generator Matrices, Parity-Check Matrices, and Dual Codes -/

section ColGenerator

open TauCeti.LinearCode

variable {F ι κ ρ : Type*} [Field F]
/-- A matrix `G : Matrix ι κ F` is a **column-generator matrix** for `C : LinearCode F ι` when its
columns span `C` (i.e. `C.IsGeneratorMatrix Gᵀ`, equivalently `LinearMap.range G.mulVecLin = C`). -/
def IsColGeneratorMatrix [Fintype κ] (C : LinearCode F ι) (G : Matrix ι κ F) : Prop :=
  C.IsGeneratorMatrix Gᵀ
/-- Defining equation for `IsColGeneratorMatrix`. -/
theorem isColGeneratorMatrix_def [Fintype κ] (C : LinearCode F ι) (G : Matrix ι κ F) :
    IsColGeneratorMatrix C G = C.IsGeneratorMatrix Gᵀ := rfl

private lemma mulVecLin_eq_vecMulLinear_transpose [Fintype κ] (G : Matrix ι κ F) :
    G.mulVecLin = Gᵀ.vecMulLinear := by
  ext m i
  simp only [Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply, Matrix.mulVec, Matrix.vecMul,
    dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- `G` is a column-generator matrix for `C` iff `LinearMap.range G.mulVecLin = C`. -/
@[simp, grind =] theorem isColGeneratorMatrix_iff_range_mulVecLin [Fintype κ] {C : LinearCode F ι}
    {G : Matrix ι κ F} : IsColGeneratorMatrix C G ↔ LinearMap.range G.mulVecLin = C := by
  rw [isColGeneratorMatrix_def, isGeneratorMatrix_def, Matrix.generatedBy_def,
    mulVecLin_eq_vecMulLinear_transpose]
/-- Membership characterization from a column-generator matrix: `c ∈ C` iff `c = G *ᵥ m` for some
message vector `m : κ → F`. -/
theorem mem_of_isColGeneratorMatrix_iff [Fintype κ] {C : LinearCode F ι} {G : Matrix ι κ F}
    (hG : IsColGeneratorMatrix C G) {c : ι → F} : c ∈ C ↔ ∃ m : κ → F, G *ᵥ m = c := by
  rw [← isColGeneratorMatrix_iff_range_mulVecLin.mp hG, LinearMap.mem_range]; rfl
/-- If `G : Matrix ι κ F` is a column-generator matrix for `C` with linearly independent columns,
then `Module.finrank F C = Fintype.card κ`. -/
theorem finrank_of_isColGeneratorMatrix_of_linearIndependent [Fintype κ] {C : LinearCode F ι}
    {G : Matrix ι κ F} (hG : IsColGeneratorMatrix C G) (hli : LinearIndependent F G.col) :
    Module.finrank F C = Fintype.card κ :=
  (card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
/-- A matrix `H : Matrix ρ ι F` is a parity-check matrix for `C` if and only if `Hᵀ` is a
column-generator matrix for `C.euclideanDual`. -/
theorem isParityCheckMatrix_iff_isColGeneratorMatrix_transpose_euclideanDual [Fintype ι] [Fintype ρ]
    {C : LinearCode F ι} {H : Matrix ρ ι F} :
    C.IsParityCheckMatrix H ↔ IsColGeneratorMatrix C.euclideanDual Hᵀ := by
  rw [isColGeneratorMatrix_def, Matrix.transpose_transpose,
    isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual]
/-- A matrix `G : Matrix ι κ F` is a column-generator matrix for `C` if and only if `Gᵀ` is a
parity-check matrix for `C.euclideanDual`. -/
theorem isColGeneratorMatrix_iff_isParityCheckMatrix_transpose_euclideanDual [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {G : Matrix ι κ F} :
    IsColGeneratorMatrix C G ↔ IsParityCheckMatrix C.euclideanDual Gᵀ := by
  rw [isColGeneratorMatrix_def, isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual]

end ColGenerator

/-! ### 3. Bounded-Distance Decoders -/

section BoundedDistDecoder
/-- A function `dec : (ι → α) → Option (ι → α)` is a **bounded-distance decoder** of strict radius
`r : ℝ` for a code `C : Set (ι → α)` if every output `some c` lies in `C` within Hamming distance
`< r` of `w`, and every codeword `c ∈ C` within Hamming distance `< r` of `w` is recovered as
`dec w = some c`. -/
def IsBoundedDistDecoder {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) (r : ℝ)
    (dec : (ι → α) → Option (ι → α)) : Prop :=
  (∀ w c, dec w = some c → c ∈ C ∧ (hammingDist w c : ℝ) < r) ∧
    (∀ w c, c ∈ C → (hammingDist w c : ℝ) < r → dec w = some c)
/-- Defining equation for `IsBoundedDistDecoder`. -/
theorem isBoundedDistDecoder_def {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α))
    (r : ℝ) (dec : (ι → α) → Option (ι → α)) :
    IsBoundedDistDecoder C r dec =
      ((∀ w c, dec w = some c → c ∈ C ∧ (hammingDist w c : ℝ) < r) ∧
        (∀ w c, c ∈ C → (hammingDist w c : ℝ) < r → dec w = some c)) := rfl

@[simp, grind =] theorem isBoundedDistDecoder_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {r : ℝ} {dec : (ι → α) → Option (ι → α)} :
    IsBoundedDistDecoder C r dec ↔
      (∀ w c, dec w = some c → c ∈ C ∧ (hammingDist w c : ℝ) < r) ∧
        (∀ w c, c ∈ C → (hammingDist w c : ℝ) < r → dec w = some c) := Iff.rfl

section DecoderAPI

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {r : ℝ}
  {dec dec₁ dec₂ : (ι → α) → Option (ι → α)}

/-- Any codeword returned by a bounded-distance decoder belongs to `C`. -/
theorem IsBoundedDistDecoder.mem (h : IsBoundedDistDecoder C r dec) {w c : ι → α}
    (hdec : dec w = some c) : c ∈ C := (h.1 w c hdec).1

/-- Any codeword returned by a bounded-distance decoder of radius `r` lies at distance `< r`. -/
theorem IsBoundedDistDecoder.hammingDist_lt (h : IsBoundedDistDecoder C r dec) {w c : ι → α}
    (hdec : dec w = some c) : (hammingDist w c : ℝ) < r := (h.1 w c hdec).2

/-- Every codeword `c ∈ C` within strict Hamming distance `< r` of `w` is decoded as `some c`. -/
theorem IsBoundedDistDecoder.eq_some_of_dist_lt (h : IsBoundedDistDecoder C r dec) {w c : ι → α}
    (hc : c ∈ C) (hwc : (hammingDist w c : ℝ) < r) : dec w = some c := h.2 w c hc hwc

/-- A bounded-distance decoder outputs `some c` iff `c ∈ C` and `hammingDist w c < r`. -/
theorem IsBoundedDistDecoder.eq_some_iff (h : IsBoundedDistDecoder C r dec) {w c : ι → α} :
    dec w = some c ↔ c ∈ C ∧ (hammingDist w c : ℝ) < r :=
  ⟨h.1 w c, fun ⟨hc, hwc⟩ ↦ h.2 w c hc hwc⟩

/-- If every codeword of `C` lies at Hamming distance `≥ r` from `w`, `dec w = none`. -/
theorem IsBoundedDistDecoder.eq_none_of_forall_le (h : IsBoundedDistDecoder C r dec) {w : ι → α}
    (hw : ∀ c ∈ C, r ≤ (hammingDist w c : ℝ)) : dec w = none :=
  Option.eq_none_iff_forall_not_mem.mpr fun c hc ↦
    not_lt_of_ge (hw c (h.mem hc)) (h.hammingDist_lt hc)

/-- A bounded-distance decoder outputs `none` iff every codeword of `C` has distance `≥ r`. -/
theorem IsBoundedDistDecoder.eq_none_iff (h : IsBoundedDistDecoder C r dec) {w : ι → α} :
    dec w = none ↔ ∀ c ∈ C, r ≤ (hammingDist w c : ℝ) :=
  ⟨fun hnone c hc ↦ le_of_not_gt fun hlt ↦
    Option.some_ne_none c ((h.2 w c hc hlt).symm.trans hnone), h.eq_none_of_forall_le⟩

/-- Two bounded-distance decoders for the same code `C` and strict radius `r` are equal. -/
theorem IsBoundedDistDecoder.unique (h₁ : IsBoundedDistDecoder C r dec₁)
    (h₂ : IsBoundedDistDecoder C r dec₂) : dec₁ = dec₂ := by
  ext w c; exact h₁.eq_some_iff.trans h₂.eq_some_iff.symm

end DecoderAPI

/-- Computable transport of a decoder `dec : (ι → α) → Option (ι → α)` along a coordinate
equivalence `e : κ ≃ ι`. -/
def reindexDecoder {ι κ α : Type*} (e : κ ≃ ι) (dec : (ι → α) → Option (ι → α))
    (w : κ → α) : Option (κ → α) := (dec (w ∘ e.symm)).map (· ∘ e)

/-- Defining equation for `reindexDecoder`. -/
theorem reindexDecoder_def {ι κ α : Type*} (e : κ ≃ ι) (dec : (ι → α) → Option (ι → α))
    (w : κ → α) : reindexDecoder e dec w = (dec (w ∘ e.symm)).map (· ∘ e) := rfl

@[simp, grind =] theorem reindexDecoder_apply {ι κ α : Type*} (e : κ ≃ ι)
    (dec : (ι → α) → Option (ι → α)) (w : κ → α) :
    reindexDecoder e dec w = (dec (w ∘ e.symm)).map (· ∘ e) := rfl

/-- Transport of `IsBoundedDistDecoder` along a coordinate equivalence `e : κ ≃ ι`. -/
theorem IsBoundedDistDecoder.comp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    {C : Set (ι → α)} {r : ℝ} {dec : (ι → α) → Option (ι → α)} (h : IsBoundedDistDecoder C r dec)
    (e : κ ≃ ι) :
    IsBoundedDistDecoder ((fun c : ι → α ↦ c ∘ e) '' C) r (reindexDecoder e dec) := by
  refine ⟨fun w y hy ↦ ?_, fun w y hy hwy ↦ ?_⟩
  · rw [reindexDecoder_apply, Option.map_eq_some_iff] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have hce : (c ∘ e) ∘ e.symm = c := funext fun i ↦ congrArg c (e.apply_symm_apply i)
    have hdist : hammingDist w (c ∘ e) = hammingDist (w ∘ e.symm) c := by
      simpa only [hce] using (Equiv.hammingDist_comp e.symm w (c ∘ e)).symm
    exact ⟨⟨c, h.mem hc, rfl⟩, hdist ▸ h.hammingDist_lt hc⟩
  · obtain ⟨c, hc, rfl⟩ := hy
    have hce : (c ∘ e) ∘ e.symm = c := funext fun i ↦ congrArg c (e.apply_symm_apply i)
    have hdist : hammingDist (w ∘ e.symm) c = hammingDist w (c ∘ e) := by
      simpa only [hce] using Equiv.hammingDist_comp e.symm w (c ∘ e)
    rw [reindexDecoder_apply, h.eq_some_of_dist_lt hc (hdist ▸ hwy), Option.map_some]

/-- Transport of `IsBoundedDistDecoder` along `TauCeti.reindex` for linear codes. -/
theorem IsBoundedDistDecoder.reindex {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq F] {C : LinearCode F ι} {r : ℝ} {dec : (ι → F) → Option (ι → F)}
    (h : IsBoundedDistDecoder (C : Set (ι → F)) r dec) (e : κ ≃ ι) :
    IsBoundedDistDecoder (TauCeti.reindex C e : Set (κ → F)) r (reindexDecoder e dec) := by
  have himg : (TauCeti.reindex C e : Set (κ → F)) =
      (fun c : ι → F ↦ c ∘ e) '' (C : Set (ι → F)) := by
    ext y; simp only [SetLike.mem_coe, mem_reindex, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, funext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, fun i ↦ congrFun hxy i⟩⟩
  exact himg ▸ h.comp_equiv e

end BoundedDistDecoder

/-! ### 4. Cyclic Duals, Binary Reed–Muller Codes, Punctured RM Cyclicity, and Circulant Algebra -/

section PrelimFactsAndClaims

/-- Whenever `p.natDegree = N`, `Polynomial.reflect N p` coincides with `p.reverse`. -/
theorem reflect_eq_reverse_of_natDegree_eq {R : Type*} [Semiring R] {N : ℕ} {p : R[X]}
    (hp : p.natDegree = N) : Polynomial.reflect N p = p.reverse := by
  subst hp; rfl

/-- **Dual of a cyclic code from its check polynomial**: for any cyclic code
`C : LinearCode F (Fin n)` (`n ≠ 0`) of dimension `k`, `(cyclicCheckPoly hC)` has degree `k`,
`Polynomial.reflect k (cyclicCheckPoly hC) = (cyclicCheckPoly hC).reverse`, and `C.euclideanDual` is
a cyclic code
generated by `Polynomial.reflect k (cyclicCheckPoly hC)` (equivalently `(cyclicCheckPoly
hC).reverse`). -/
theorem cyclicDual_checkPoly_reverse {F : Type*} [Field F] {n k : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hdim : Module.finrank F C = k) :
    (cyclicCheckPoly hC).natDegree = k ∧
      Polynomial.reflect k (cyclicCheckPoly hC) = (cyclicCheckPoly hC).reverse ∧
      IsCyclicCode C.euclideanDual ∧
      C.euclideanDual = cyclicCodeOfGenPoly n (Polynomial.reflect k (cyclicCheckPoly hC)) ∧
      C.euclideanDual = cyclicCodeOfGenPoly n (cyclicCheckPoly hC).reverse := by
  have hdeg : (cyclicCheckPoly hC).natDegree = k := (natDegree_checkPoly hC).trans hdim
  have href := reflect_eq_reverse_of_natDegree_eq hdeg
  have hdual := euclideanDual_eq_cyclicCodeOfGenPoly_checkPoly_reverse hC
  exact ⟨hdeg, href, hC.euclideanDual, href ▸ hdual, hdual⟩

private lemma cast_lt_div_two_iff {d N : ℕ} : (d : ℝ) < (N : ℝ) / 2 ↔ 2 * d < N :=
  ⟨fun h ↦ by exact_mod_cast (show ((2 * d : ℕ) : ℝ) < N by push_cast; linarith),
    fun h ↦ by have h2 : ((2 * d : ℕ) : ℝ) < N := (by exact_mod_cast h); push_cast at h2; linarith⟩

/-- Reed's majority-logic decoder `reedMajorityDecode r m hrm` (`r ≤ m`) is a computable
bounded-distance decoder for `reedMullerCode (ZMod 2) (r : ℤ) m` up to `2 ^ (m - r) / 2`. -/
theorem isBoundedDistDecoder_reedMajorityDecode {r m : ℕ} (hrm : r ≤ m) :
    IsBoundedDistDecoder (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2))
      ((2 ^ (m - r) : ℝ) / 2) (reedMajorityDecode r m hrm) := by
  refine ⟨fun w c hdec ↦ ⟨reedMajorityDecode_mem hdec, ?_⟩, fun w c hc hwc ↦ ?_⟩
  · simpa using (cast_lt_div_two_iff.mpr (hammingDist_lt_of_reedMajorityDecode_eq_some hdec))
  · exact reedMajorityDecode_eq_some_of_dist_lt hrm hc (cast_lt_div_two_iff.mp (by simpa using hwc))

/-- **Binary Reed–Muller minimum distance, majority decoding, and Euclidean duality**: for
`r < m`, `reedMullerCode (ZMod 2) (r : ℤ) m` has minimum Hamming distance `2 ^ (m - r)`, is
bounded-distance decoded up to `2 ^ (m - r) / 2` by `reedMajorityDecode r m hrm.le`, and has
Euclidean dual `reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m`. -/
theorem reedMullerCode_binary_distance_decode_dual {r m : ℕ} (hrm : r < m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
        2 ^ (m - r) ∧
      IsBoundedDistDecoder (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2))
        ((2 ^ (m - r) : ℝ) / 2) (reedMajorityDecode r m hrm.le) ∧
      (reedMullerCode (ZMod 2) (r : ℤ) m).euclideanDual =
        reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  refine ⟨hammingMinDist_reedMullerCode_zmod_two r m hrm.le,
    isBoundedDistDecoder_reedMajorityDecode hrm.le, ?_⟩
  rw [euclideanDual_reedMullerCode, ZMod.card]; congr 2; omega

/-- For `r < m`, `puncturedReedMullerDecode r m hrm` is a bounded-distance decoder of radius
`(2 ^ (m - r) - 1) / 2` for `puncture (reedMullerCode (ZMod 2) r m) {0}ᶜ`. -/
theorem isBoundedDistDecoder_puncturedReedMullerDecode {r m : ℕ} (hrm : r < m) :
    IsBoundedDistDecoder
      (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ) :
        Set (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2))
      (((2 ^ (m - r) - 1 : ℕ) : ℝ) / 2) (puncturedReedMullerDecode r m hrm) :=
  ⟨fun _ _ hdec ↦ ⟨puncturedReedMullerDecode_mem hdec,
    cast_lt_div_two_iff.mpr (hammingDist_lt_of_puncturedReedMullerDecode_eq_some hdec)⟩,
    fun _ _ hy hwy ↦ puncturedReedMullerDecode_eq_some_of_dist_lt hrm hy
      (cast_lt_div_two_iff.mp hwy)⟩

/-- Reindexed bounded-distance decoding of `puncture (reedMullerCode (ZMod 2) r m) {0}ᶜ` (`r < m`)
along `e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))`. -/
theorem isBoundedDistDecoder_puncturedReedMullerDecodeReindex {κ : Type*} [Fintype κ] {r m : ℕ}
    (hrm : r < m) (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) :
    IsBoundedDistDecoder
      (reindex (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) e : Set (κ → ZMod 2))
      (((2 ^ (m - r) - 1 : ℕ) : ℝ) / 2) (puncturedReedMullerDecodeReindex r m hrm e) :=
  funext (puncturedReedMullerDecodeReindex_def r m hrm e) ▸
    (isBoundedDistDecoder_puncturedReedMullerDecode hrm).reindex e

/-- For `s ≤ m`, `shortenedReedMullerDecode s m hsm` is a bounded-distance decoder of radius
`2 ^ (m - s) / 2` for `shorten (reedMullerCode (ZMod 2) s m) {0}ᶜ`. -/
theorem isBoundedDistDecoder_shortenedReedMullerDecode {s m : ℕ} (hsm : s ≤ m) :
    IsBoundedDistDecoder
      (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) :
        Set (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2))
      ((2 ^ (m - s) : ℝ) / 2) (shortenedReedMullerDecode s m hsm) :=
  ⟨fun _ _ hdec ↦ ⟨shortenedReedMullerDecode_mem hdec, by
    simpa using cast_lt_div_two_iff.mpr (hammingDist_lt_of_shortenedReedMullerDecode_eq_some hdec)⟩,
    fun _ _ hy hwy ↦ shortenedReedMullerDecode_eq_some_of_dist_lt hsm hy
      (cast_lt_div_two_iff.mp (by simpa using hwy))⟩

/-- Reindexed bounded-distance decoding of `shorten (reedMullerCode (ZMod 2) s m) {0}ᶜ` (`s ≤ m`)
along `e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))`. -/
theorem isBoundedDistDecoder_shortenedReedMullerDecodeReindex {κ : Type*} [Fintype κ] {s m : ℕ}
    (hsm : s ≤ m) (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) :
    IsBoundedDistDecoder
      (reindex (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) e : Set (κ → ZMod 2))
      ((2 ^ (m - s) : ℝ) / 2) (shortenedReedMullerDecodeReindex s m hsm e) :=
  funext (shortenedReedMullerDecodeReindex_def s m hsm e) ▸
    (isBoundedDistDecoder_shortenedReedMullerDecode hsm).reindex e

/-- Given an $\mathbb{F}_2$-linear equivalence `φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)` on a field `E`,
`α : Eˣ` generates `Eˣ` iff `(α : E)` is a primitive `(2 ^ m - 1)`-th root of unity. -/
theorem zpowers_eq_top_iff_isPrimitiveRoot_two_pow_sub_one {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {m : ℕ} (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (α : Eˣ) :
    (∀ u : Eˣ, u ∈ Subgroup.zpowers α) ↔ IsPrimitiveRoot (α : E) (2 ^ m - 1) := by
  have _ : Finite E := Finite.of_equiv (Fin m → ZMod 2) φ.symm.toEquiv
  have hcardE : Nat.card E = 2 ^ m := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  rw [← Subgroup.eq_top_iff', ← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, Nat.card_units,
    hcardE, IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]

/-- If `φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)` and `α : Eˣ` generates `Eˣ`, then `(α : E)` is a
primitive `(Fintype.card (ZMod 2) ^ m - 1)`-th root of unity. -/
theorem isPrimitiveRoot_card_zmod_two_of_generator {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {α : Eˣ}
    (hα : ∀ u : Eˣ, u ∈ Subgroup.zpowers α) :
    IsPrimitiveRoot (α : E) (Fintype.card (ZMod 2) ^ m - 1) := by
  rw [ZMod.card]; exact (zpowers_eq_top_iff_isPrimitiveRoot_two_pow_sub_one φ α).mp hα

/-- **Kasami–Lin–Peterson cyclicity from a multiplicative-group generator**: for any field
extension `E` over `ZMod 2`, $\mathbb{F}_2$-linear bijection `φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)`,
and generator `α : Eˣ` of `Eˣ`, `0 < m` and the punctured Reed–Muller code ordered by `φ (α ^ i)`
is cyclic. -/
theorem isCyclicCode_puncturedReedMuller_of_generator {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (r : ℕ) {m : ℕ} (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {α : Eˣ}
    (hα : ∀ u : Eˣ, u ∈ Subgroup.zpowers α) :
    0 < m ∧ IsCyclicCode (puncturedReedMullerCyclic (ZMod 2) (r : ℤ) m φ
      (isPrimitiveRoot_card_zmod_two_of_generator φ hα)) := by
  have hm : 0 < m := by
    by_contra hm0; have h0 : m = 0 := by omega
    subst h0; exact one_ne_zero (φ.injective (Subsingleton.elim (φ 1) (φ 0)))
  exact ⟨hm, isCyclicCode_puncturedReedMullerCyclic (r : ℤ) m φ
    (isPrimitiveRoot_card_zmod_two_of_generator φ hα)⟩

/-- For `k ≠ 0`, column `0` of `Matrix.circulant a` equals `a`. -/
theorem circulant_firstCol {R : Type*} {k : ℕ} [NeZero k] (a : Fin k → R) :
    (fun i : Fin k ↦ Matrix.circulant a i 0) = a := by ext i; simp [Matrix.circulant]

/-- **Circulant matrix–vector multiplication via polynomials modulo $X^k - 1$**: over any
commutative ring `R` (`k ≠ 0`), `Matrix.circulant a` has first column `a`, and for every
`m : Fin k → R`, `Matrix.circulant a *ᵥ m` is the length-`k` coefficient vector of the degree-`< k`
polynomial `(codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1)`. -/
theorem circulant_mulVec_eq_polyToCodeword_of_firstCol {R : Type*} [CommRing R] {k : ℕ}
    [NeZero k] (a : Fin k → R) :
    (fun i : Fin k ↦ Matrix.circulant a i 0) = a ∧
      ∀ m : Fin k → R,
        Matrix.circulant a *ᵥ m =
          polyToCodeword k ((codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1)) ∧
        ((codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1)).degree < (k : WithBot ℕ) := by
  refine ⟨circulant_firstCol a, fun m ↦
    ⟨Matrix.circulant_mulVec_eq_polyToCodeword_modByMonic a m, ?_⟩⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim ((codewordToPoly a * codewordToPoly m) %ₘ (X ^ k - 1)) 0,
      Polynomial.degree_zero]
    exact WithBot.bot_lt_coe k
  · have hmonic : (X ^ k - 1 : R[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne k)
    have hdeg : (X ^ k - 1 : R[X]).degree = (k : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos k) (1 : R)
    simpa only [hdeg] using
      Polynomial.degree_modByMonic_lt (codewordToPoly a * codewordToPoly m) hmonic

end PrelimFactsAndClaims

/-! ### 5. Canonical Block Indexing on `Fin (t * k)` and Stacked / Systematic Matrices -/

section BlockWords

variable {t k : ℕ} {R α : Type*}

/-- Extracts the `b`-th length-`k` block of `w : Fin (t * k) → α` along `finProdFinEquiv`. -/
def blockSlice (w : Fin (t * k) → α) (b : Fin t) : Fin k → α :=
  fun j ↦ w (finProdFinEquiv (b, j))

/-- Assembles `t` blocks `u : Fin t → Fin k → α` into a word `Fin (t * k) → α` along
`finProdFinEquiv`. -/
def ofBlocks (u : Fin t → Fin k → α) : Fin (t * k) → α :=
  fun idx ↦ u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Concatenates two length-`k` blocks `w₀, w₁ : Fin k → α` into a word `Fin (2 * k) → α`. -/
def pairBlocks (w₀ w₁ : Fin k → α) : Fin (2 * k) → α := ofBlocks ![w₀, w₁]

/-- First length-`k` block of `w : Fin (2 * k) → α`. -/
def fstBlock (w : Fin (2 * k) → α) : Fin k → α := blockSlice w 0

/-- Second length-`k` block of `w : Fin (2 * k) → α`. -/
def sndBlock (w : Fin (2 * k) → α) : Fin k → α := blockSlice w 1

/-- Defining equation for `blockSlice`. -/
theorem blockSlice_def (w : Fin (t * k) → α) (b : Fin t) :
    blockSlice w b = fun j ↦ w (finProdFinEquiv (b, j)) := rfl
/-- Defining equation for `ofBlocks`. -/
theorem ofBlocks_def (u : Fin t → Fin k → α) :
    ofBlocks u = fun idx ↦ u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl
/-- Defining equation for `pairBlocks`. -/
theorem pairBlocks_def (w₀ w₁ : Fin k → α) : pairBlocks w₀ w₁ = ofBlocks ![w₀, w₁] := rfl
/-- Defining equation for `fstBlock`. -/
theorem fstBlock_def (w : Fin (2 * k) → α) : fstBlock w = blockSlice w 0 := rfl
/-- Defining equation for `sndBlock`. -/
theorem sndBlock_def (w : Fin (2 * k) → α) : sndBlock w = blockSlice w 1 := rfl

@[simp, grind =] theorem blockSlice_ofBlocks (u : Fin t → Fin k → α) (b : Fin t) :
    blockSlice (ofBlocks u) b = u b := by ext j; simp [blockSlice, ofBlocks]

@[simp, grind =] theorem ofBlocks_blockSlice (w : Fin (t * k) → α) :
    ofBlocks (blockSlice w) = w := by
  ext idx; change w (finProdFinEquiv (finProdFinEquiv.symm idx)) = w idx
  rw [Equiv.apply_symm_apply]

/-- Two words in `Fin (t * k) → α` are equal iff all of their `t` blocks agree. -/
theorem eq_of_forall_blockSlice_eq {w₁ w₂ : Fin (t * k) → α}
    (h : ∀ b : Fin t, blockSlice w₁ b = blockSlice w₂ b) : w₁ = w₂ := by
  rw [← ofBlocks_blockSlice w₁, ← ofBlocks_blockSlice w₂, funext h]

@[simp, grind =] theorem fstBlock_pairBlocks (w₀ w₁ : Fin k → α) :
    fstBlock (pairBlocks w₀ w₁) = w₀ := by
  rw [fstBlock_def, pairBlocks_def, blockSlice_ofBlocks]; rfl

@[simp, grind =] theorem sndBlock_pairBlocks (w₀ w₁ : Fin k → α) :
    sndBlock (pairBlocks w₀ w₁) = w₁ := by
  rw [sndBlock_def, pairBlocks_def, blockSlice_ofBlocks]; rfl

@[simp, grind =] theorem pairBlocks_fstBlock_sndBlock (w : Fin (2 * k) → α) :
    pairBlocks (fstBlock w) (sndBlock w) = w :=
  eq_of_forall_blockSlice_eq fun b ↦ by
    fin_cases b <;> exact blockSlice_ofBlocks ![fstBlock w, sndBlock w] _

/-- Two words in `Fin (2 * k) → α` are equal iff their first and second blocks agree. -/
theorem eq_of_fstBlock_eq_of_sndBlock_eq {w₁ w₂ : Fin (2 * k) → α}
    (h₀ : fstBlock w₁ = fstBlock w₂) (h₁ : sndBlock w₁ = sndBlock w₂) : w₁ = w₂ := by
  rw [← pairBlocks_fstBlock_sndBlock w₁, ← pairBlocks_fstBlock_sndBlock w₂, h₀, h₁]

@[simp, grind =] theorem blockSlice_zero [Zero α] (b : Fin t) :
    blockSlice (0 : Fin (t * k) → α) b = 0 := rfl
@[simp, grind =] theorem blockSlice_add [Add α] (w₁ w₂ : Fin (t * k) → α) (b : Fin t) :
    blockSlice (w₁ + w₂) b = blockSlice w₁ b + blockSlice w₂ b := rfl
@[simp, grind =] theorem blockSlice_neg [Neg α] (w : Fin (t * k) → α) (b : Fin t) :
    blockSlice (-w) b = -blockSlice w b := rfl
@[simp, grind =] theorem blockSlice_sub [Sub α] (w₁ w₂ : Fin (t * k) → α) (b : Fin t) :
    blockSlice (w₁ - w₂) b = blockSlice w₁ b - blockSlice w₂ b := rfl
@[simp, grind =] theorem blockSlice_smul [SMul R α] (c : R) (w : Fin (t * k) → α) (b : Fin t) :
    blockSlice (c • w) b = c • blockSlice w b := rfl
@[simp, grind =] theorem ofBlocks_zero [Zero α] : ofBlocks (0 : Fin t → Fin k → α) = 0 := rfl
@[simp, grind =] theorem ofBlocks_add [Add α] (u v : Fin t → Fin k → α) :
    ofBlocks (u + v) = ofBlocks u + ofBlocks v := rfl
@[simp, grind =] theorem ofBlocks_neg [Neg α] (u : Fin t → Fin k → α) :
    ofBlocks (-u) = -ofBlocks u := rfl
@[simp, grind =] theorem ofBlocks_sub [Sub α] (u v : Fin t → Fin k → α) :
    ofBlocks (u - v) = ofBlocks u - ofBlocks v := rfl
@[simp, grind =] theorem ofBlocks_smul [SMul R α] (c : R) (u : Fin t → Fin k → α) :
    ofBlocks (c • u) = c • ofBlocks u := rfl

/-- `ofBlocks u = 0` iff every block `u b` is `0`. -/
theorem ofBlocks_eq_zero_iff [Zero α] {u : Fin t → Fin k → α} :
    ofBlocks u = 0 ↔ ∀ b : Fin t, u b = 0 :=
  ⟨fun h b ↦ by simpa using congrArg (fun w ↦ blockSlice w b) h,
    fun h ↦ by rw [show u = 0 from funext h, ofBlocks_zero]⟩

@[simp, grind =] theorem fstBlock_zero [Zero α] : fstBlock (0 : Fin (2 * k) → α) = 0 := rfl
@[simp, grind =] theorem fstBlock_add [Add α] (w₁ w₂ : Fin (2 * k) → α) :
    fstBlock (w₁ + w₂) = fstBlock w₁ + fstBlock w₂ := rfl
@[simp, grind =] theorem fstBlock_neg [Neg α] (w : Fin (2 * k) → α) :
    fstBlock (-w) = -fstBlock w := rfl
@[simp, grind =] theorem fstBlock_sub [Sub α] (w₁ w₂ : Fin (2 * k) → α) :
    fstBlock (w₁ - w₂) = fstBlock w₁ - fstBlock w₂ := rfl
@[simp, grind =] theorem fstBlock_smul [SMul R α] (c : R) (w : Fin (2 * k) → α) :
    fstBlock (c • w) = c • fstBlock w := rfl
@[simp, grind =] theorem sndBlock_zero [Zero α] : sndBlock (0 : Fin (2 * k) → α) = 0 := rfl
@[simp, grind =] theorem sndBlock_add [Add α] (w₁ w₂ : Fin (2 * k) → α) :
    sndBlock (w₁ + w₂) = sndBlock w₁ + sndBlock w₂ := rfl
@[simp, grind =] theorem sndBlock_neg [Neg α] (w : Fin (2 * k) → α) :
    sndBlock (-w) = -sndBlock w := rfl
@[simp, grind =] theorem sndBlock_sub [Sub α] (w₁ w₂ : Fin (2 * k) → α) :
    sndBlock (w₁ - w₂) = sndBlock w₁ - sndBlock w₂ := rfl
@[simp, grind =] theorem sndBlock_smul [SMul R α] (c : R) (w : Fin (2 * k) → α) :
    sndBlock (c • w) = c • sndBlock w := rfl
@[simp, grind =] theorem pairBlocks_zero [Zero α] : pairBlocks (0 : Fin k → α) 0 = 0 :=
  eq_of_fstBlock_eq_of_sndBlock_eq (fstBlock_pairBlocks 0 0) (sndBlock_pairBlocks 0 0)
@[simp, grind =] theorem pairBlocks_add [Add α] (u₀ u₁ v₀ v₁ : Fin k → α) :
    pairBlocks (u₀ + v₀) (u₁ + v₁) = pairBlocks u₀ u₁ + pairBlocks v₀ v₁ :=
  eq_of_fstBlock_eq_of_sndBlock_eq (by simp) (by simp)
@[simp, grind =] theorem pairBlocks_neg [Neg α] (w₀ w₁ : Fin k → α) :
    pairBlocks (-w₀) (-w₁) = -pairBlocks w₀ w₁ :=
  eq_of_fstBlock_eq_of_sndBlock_eq (by simp) (by simp)
@[simp, grind =] theorem pairBlocks_sub [Sub α] (u₀ u₁ v₀ v₁ : Fin k → α) :
    pairBlocks (u₀ - v₀) (u₁ - v₁) = pairBlocks u₀ u₁ - pairBlocks v₀ v₁ :=
  eq_of_fstBlock_eq_of_sndBlock_eq (by simp) (by simp)
@[simp, grind =] theorem pairBlocks_smul [SMul R α] (c : R) (w₀ w₁ : Fin k → α) :
    pairBlocks (c • w₀) (c • w₁) = c • pairBlocks w₀ w₁ :=
  eq_of_fstBlock_eq_of_sndBlock_eq (by simp) (by simp)

/-- `pairBlocks w₀ w₁ = 0` iff `w₀ = 0` and `w₁ = 0`. -/
theorem pairBlocks_eq_zero_iff [Zero α] {w₀ w₁ : Fin k → α} :
    pairBlocks w₀ w₁ = 0 ↔ w₀ = 0 ∧ w₁ = 0 :=
  ⟨fun h ↦ ⟨by simpa using congrArg fstBlock h, by simpa using congrArg sndBlock h⟩,
    fun ⟨h₀, h₁⟩ ↦ by rw [h₀, h₁, pairBlocks_zero]⟩

@[simp, grind =] theorem pairBlocks_inj {u₀ u₁ v₀ v₁ : Fin k → α} :
    pairBlocks u₀ u₁ = pairBlocks v₀ v₁ ↔ u₀ = v₀ ∧ u₁ = v₁ :=
  ⟨fun h ↦ ⟨by simpa using congrArg fstBlock h, by simpa using congrArg sndBlock h⟩,
    fun ⟨h₀, h₁⟩ ↦ by rw [h₀, h₁]⟩

@[simp, grind =] theorem hammingDist_ofBlocks [DecidableEq α] (u v : Fin t → Fin k → α) :
    hammingDist (ofBlocks u) (ofBlocks v) = ∑ b : Fin t, hammingDist (u b) (v b) := by
  have hcomp : hammingDist (ofBlocks u) (ofBlocks v) =
      hammingDist (fun p : Fin t × Fin k ↦ u p.1 p.2) (fun p : Fin t × Fin k ↦ v p.1 p.2) := by
    simpa [ofBlocks, Function.comp_def] using
      (Equiv.hammingDist_comp finProdFinEquiv (ofBlocks u) (ofBlocks v)).symm
  rw [hcomp]; simp_rw [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_prod_type fun p : Fin t × Fin k ↦ if u p.1 p.2 ≠ v p.1 p.2 then 1 else 0

/-- Blockwise decomposition of `hammingDist` on `Fin (t * k) → α`. -/
theorem hammingDist_eq_sum_blockSlice [DecidableEq α] (w₁ w₂ : Fin (t * k) → α) :
    hammingDist w₁ w₂ = ∑ b : Fin t, hammingDist (blockSlice w₁ b) (blockSlice w₂ b) := by
  conv_lhs => rw [← ofBlocks_blockSlice w₁, ← ofBlocks_blockSlice w₂]
  exact hammingDist_ofBlocks (blockSlice w₁) (blockSlice w₂)

@[simp, grind =] theorem hammingNorm_ofBlocks [Zero α] [DecidableEq α] (u : Fin t → Fin k → α) :
    hammingNorm (ofBlocks u) = ∑ b : Fin t, hammingNorm (u b) := by
  simpa only [hammingDist_zero_right, ofBlocks_zero, Pi.zero_apply] using hammingDist_ofBlocks u 0

/-- Blockwise decomposition of `hammingNorm` on `Fin (t * k) → α`. -/
theorem hammingNorm_eq_sum_blockSlice [Zero α] [DecidableEq α] (w : Fin (t * k) → α) :
    hammingNorm w = ∑ b : Fin t, hammingNorm (blockSlice w b) := by
  conv_lhs => rw [← ofBlocks_blockSlice w]; exact hammingNorm_ofBlocks (blockSlice w)

@[simp, grind =] theorem hammingDist_pairBlocks [DecidableEq α] (u₀ u₁ v₀ v₁ : Fin k → α) :
    hammingDist (pairBlocks u₀ u₁) (pairBlocks v₀ v₁) =
      hammingDist u₀ v₀ + hammingDist u₁ v₁ := by
  rw [pairBlocks_def, pairBlocks_def, hammingDist_ofBlocks, Fin.sum_univ_two]; rfl

/-- Two-block decomposition of `hammingDist` on `Fin (2 * k) → α`. -/
theorem hammingDist_eq_fstBlock_add_sndBlock [DecidableEq α] (w₁ w₂ : Fin (2 * k) → α) :
    hammingDist w₁ w₂ = hammingDist (fstBlock w₁) (fstBlock w₂) +
      hammingDist (sndBlock w₁) (sndBlock w₂) := by
  conv_lhs => rw [← pairBlocks_fstBlock_sndBlock w₁, ← pairBlocks_fstBlock_sndBlock w₂]
  exact hammingDist_pairBlocks _ _ _ _

@[simp, grind =] theorem hammingNorm_pairBlocks [Zero α] [DecidableEq α] (w₀ w₁ : Fin k → α) :
    hammingNorm (pairBlocks w₀ w₁) = hammingNorm w₀ + hammingNorm w₁ := by
  rw [pairBlocks_def, hammingNorm_ofBlocks, Fin.sum_univ_two]; rfl

/-- Two-block decomposition of `hammingNorm` on `Fin (2 * k) → α`. -/
theorem hammingNorm_eq_fstBlock_add_sndBlock [Zero α] [DecidableEq α] (w : Fin (2 * k) → α) :
    hammingNorm w = hammingNorm (fstBlock w) + hammingNorm (sndBlock w) := by
  conv_lhs => rw [← pairBlocks_fstBlock_sndBlock w]; exact hammingNorm_pairBlocks _ _

end BlockWords

section BlockMatrices

/-- Vertically stacks `t` square matrices `B : Fin t → Matrix (Fin k) (Fin k) R` into a
`(t * k) × k` matrix along `finProdFinEquiv`. -/
def stackColMatrix {t k : ℕ} {R : Type*} (B : Fin t → Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (t * k)) (Fin k) R :=
  Matrix.of fun idx c ↦ B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 c

/-- Defining equation for `stackColMatrix`. -/
theorem stackColMatrix_def {t k : ℕ} {R : Type*} (B : Fin t → Matrix (Fin k) (Fin k) R) :
    stackColMatrix B =
      Matrix.of fun idx c ↦ B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 c := rfl

@[simp, grind =] theorem stackColMatrix_mulVec {t k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (B : Fin t → Matrix (Fin k) (Fin k) R) (m : Fin k → R) :
    stackColMatrix B *ᵥ m = ofBlocks fun b ↦ B b *ᵥ m := by
  ext idx; simp [stackColMatrix, ofBlocks, Matrix.mulVec, dotProduct]

/-- Whenever at least one block `B b₀` equals the identity matrix `1`, the columns of
`stackColMatrix B` are linearly independent over any commutative ring `R`. -/
theorem linearIndependent_col_stackColMatrix_of_eq_one {t k : ℕ} {R : Type*} [CommRing R]
    {B : Fin t → Matrix (Fin k) (Fin k) R} {b₀ : Fin t} (hb₀ : B b₀ = 1) :
    LinearIndependent R (stackColMatrix B).col := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmul : stackColMatrix B *ᵥ g = 0 :=
    funext fun idx ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg idx
  have hslice := congrArg (fun w ↦ blockSlice w b₀) hmul
  rw [stackColMatrix_mulVec, blockSlice_ofBlocks, hb₀, Matrix.one_mulVec, blockSlice_zero] at hslice
  exact congrFun hslice

/-- The `(2 * k) × k` systematic column-generator matrix
$\begin{pmatrix} I_k \\ A \end{pmatrix}$. -/
def systematicColMatrix {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin k) (Fin k) R) : Matrix (Fin (2 * k)) (Fin k) R := stackColMatrix ![1, A]

/-- Defining equation for `systematicColMatrix`. -/
theorem systematicColMatrix_def {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin k) (Fin k) R) : systematicColMatrix A = stackColMatrix ![1, A] := rfl

@[simp, grind =] theorem systematicColMatrix_mulVec {k : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin k) (Fin k) R) (m : Fin k → R) :
    systematicColMatrix A *ᵥ m = pairBlocks m (A *ᵥ m) := by
  rw [systematicColMatrix_def, stackColMatrix_mulVec]
  exact eq_of_fstBlock_eq_of_sndBlock_eq
    (by rw [fstBlock_def, blockSlice_ofBlocks, fstBlock_pairBlocks]; simp)
    (by rw [sndBlock_def, blockSlice_ofBlocks, sndBlock_pairBlocks]; simp)

/-- The linear code in `Fin (2 * k) → F` generated by the columns of `systematicColMatrix A`. -/
noncomputable def systematicCode {k : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin k) (Fin k) F) : LinearCode F (Fin (2 * k)) :=
  (systematicColMatrix A)ᵀ.generatedBy

/-- Defining equation for `systematicCode`. -/
theorem systematicCode_def {k : ℕ} {F : Type*} [Field F] (A : Matrix (Fin k) (Fin k) F) :
    systematicCode A = (systematicColMatrix A)ᵀ.generatedBy := rfl

/-- `systematicColMatrix A` is a column-generator matrix for `systematicCode A`. -/
theorem isColGeneratorMatrix_systematicCode {k : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin k) (Fin k) F) :
    IsColGeneratorMatrix (systematicCode A) (systematicColMatrix A) := by
  rw [isColGeneratorMatrix_def, TauCeti.LinearCode.isGeneratorMatrix_def, systematicCode_def]

/-- Existential message characterization of membership in `systematicCode A`. -/
theorem mem_systematicCode_iff_exists {k : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin k) (Fin k) F} {c : Fin (2 * k) → F} :
    c ∈ systematicCode A ↔ ∃ m : Fin k → F, pairBlocks m (A *ᵥ m) = c := by
  rw [mem_of_isColGeneratorMatrix_iff (isColGeneratorMatrix_systematicCode A)]
  simp only [systematicColMatrix_mulVec]

@[simp, grind =] theorem mem_systematicCode_iff {k : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin k) (Fin k) F} {c : Fin (2 * k) → F} :
    c ∈ systematicCode A ↔ sndBlock c = A *ᵥ fstBlock c := by
  rw [mem_systematicCode_iff_exists]
  exact ⟨fun ⟨m, hm⟩ ↦ by subst hm; simp, fun h ↦ ⟨fstBlock c, by
    rw [← h, pairBlocks_fstBlock_sndBlock]⟩⟩

/-- Every systematic code `systematicCode A` on `Fin (2 * k)` has exact dimension `k`. -/
@[simp] theorem finrank_systematicCode {k : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin k) (Fin k) F) : Module.finrank F (systematicCode A) = k := by
  have hli : LinearIndependent F (systematicColMatrix A).col :=
    linearIndependent_col_stackColMatrix_of_eq_one (b₀ := (0 : Fin 2)) rfl
  simpa using finrank_of_isColGeneratorMatrix_of_linearIndependent
    (isColGeneratorMatrix_systematicCode A) hli

/-- When `1 ≤ k`, `systematicCode A` contains at least two distinct codewords. -/
theorem nontrivial_systematicCode {k : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin k) (Fin k) F) (hk : 1 ≤ k) :
    (systematicCode A : Set (Fin (2 * k) → F)).Nontrivial := by
  let c : Fin (2 * k) → F := pairBlocks (fun _ ↦ 1) (A *ᵥ fun _ ↦ 1)
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hfst := congrFun (congrArg fstBlock h0) ⟨0, hk⟩; simp [c] at hfst
  exact ⟨0, (systematicCode A).zero_mem, c, by simp [c], hc_ne.symm⟩

end BlockMatrices

/-! ### 6. $t$-Circulant / Double-Circulant Codes and $t$-Weldon / Wozencraft Codes -/

section CirculantAndWeldonEnsembles

universe u

/-- Canonical `(t * k) × k` column-generator matrix of a $t$-circulant code, stacking `I_k` on top
of `Matrix.circulant (a 0), …, Matrix.circulant (a (t - 2))`. -/
def tCirculantGenMatrix {t k : ℕ} {R : Type*} [Zero R] [One R]
    (a : Fin (t - 1) → Fin k → R) : Matrix (Fin (t * k)) (Fin k) R :=
  stackColMatrix fun b : Fin t ↦
    if hb : (b : ℕ) = 0 then 1 else Matrix.circulant (a ⟨(b : ℕ) - 1, by omega⟩)

/-- Defining equation for `tCirculantGenMatrix`. -/
theorem tCirculantGenMatrix_def {t k : ℕ} {R : Type*} [Zero R] [One R]
    (a : Fin (t - 1) → Fin k → R) :
    tCirculantGenMatrix a = stackColMatrix fun b : Fin t ↦
      if hb : (b : ℕ) = 0 then 1 else Matrix.circulant (a ⟨(b : ℕ) - 1, by omega⟩) := rfl

@[simp, grind =] theorem blockSlice_tCirculantGenMatrix_mulVec_zero {t k : ℕ} {R : Type*}
    [NonAssocSemiring R] (ht : 1 ≤ t) (a : Fin (t - 1) → Fin k → R) (m : Fin k → R) :
    blockSlice (tCirculantGenMatrix a *ᵥ m) ⟨0, ht⟩ = m := by simp [tCirculantGenMatrix_def]

@[simp, grind =] theorem blockSlice_tCirculantGenMatrix_mulVec_succ {t k : ℕ} {R : Type*}
    [NonAssocSemiring R] (a : Fin (t - 1) → Fin k → R) (m : Fin k → R) (i : Fin (t - 1)) :
    blockSlice (tCirculantGenMatrix a *ᵥ m) ⟨(i : ℕ) + 1, by omega⟩ =
      Matrix.circulant (a i) *ᵥ m := by simp [tCirculantGenMatrix_def]

section TCirculantField
variable {t k : ℕ} {F : Type*} [Field F]

/-- The **$t$-circulant linear code** generated by the columns of `tCirculantGenMatrix a`. -/
noncomputable def tCirculantCode (a : Fin (t - 1) → Fin k → F) : LinearCode F (Fin (t * k)) :=
  (tCirculantGenMatrix a)ᵀ.generatedBy

/-- Defining equation for `tCirculantCode`. -/
theorem tCirculantCode_def (a : Fin (t - 1) → Fin k → F) :
    tCirculantCode a = (tCirculantGenMatrix a)ᵀ.generatedBy := rfl

/-- `tCirculantGenMatrix a` is a column-generator matrix for `tCirculantCode a`. -/
theorem isColGeneratorMatrix_tCirculantCode (a : Fin (t - 1) → Fin k → F) :
    IsColGeneratorMatrix (tCirculantCode a) (tCirculantGenMatrix a) := by
  rw [isColGeneratorMatrix_def, TauCeti.LinearCode.isGeneratorMatrix_def, tCirculantCode_def]

/-- Existential message characterization of membership in `tCirculantCode a`. -/
theorem mem_tCirculantCode_iff_exists {a : Fin (t - 1) → Fin k → F} {c : Fin (t * k) → F} :
    c ∈ tCirculantCode a ↔ ∃ m : Fin k → F, tCirculantGenMatrix a *ᵥ m = c :=
  mem_of_isColGeneratorMatrix_iff (isColGeneratorMatrix_tCirculantCode a)

/-- Blockwise characterization of membership in `tCirculantCode a` for `1 ≤ t`. -/
theorem mem_tCirculantCode_iff_blockSlice (ht : 1 ≤ t) {a : Fin (t - 1) → Fin k → F}
    {c : Fin (t * k) → F} :
    c ∈ tCirculantCode a ↔
      ∀ i : Fin (t - 1),
        blockSlice c ⟨(i : ℕ) + 1, by omega⟩ = Matrix.circulant (a i) *ᵥ blockSlice c ⟨0, ht⟩ := by
  rw [mem_tCirculantCode_iff_exists]
  refine ⟨fun ⟨m, hm⟩ i ↦ by subst hm; simp, fun h ↦ ⟨blockSlice c ⟨0, ht⟩,
    eq_of_forall_blockSlice_eq fun b ↦ ?_⟩⟩
  by_cases hb0 : (b : ℕ) = 0
  · rw [show b = ⟨0, ht⟩ from Fin.ext hb0]
    exact blockSlice_tCirculantGenMatrix_mulVec_zero ht _ _
  · let i : Fin (t - 1) := ⟨(b : ℕ) - 1, by omega⟩
    rw [show b = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega),
      blockSlice_tCirculantGenMatrix_mulVec_succ, h i]

@[simp] theorem finrank_tCirculantCode (ht : 1 ≤ t) (a : Fin (t - 1) → Fin k → F) :
    Module.finrank F (tCirculantCode a) = k := by
  have hli : LinearIndependent F (tCirculantGenMatrix a).col :=
    linearIndependent_col_stackColMatrix_of_eq_one (b₀ := ⟨0, ht⟩) (by simp)
  simpa using finrank_of_isColGeneratorMatrix_of_linearIndependent
    (isColGeneratorMatrix_tCirculantCode a) hli

/-- The **double-circulant code** in `Fin (2 * k) → F` with first circulant column `a : Fin k → F`,
defined as `systematicCode (Matrix.circulant a)`. -/
noncomputable def doubleCirculantCode (a : Fin k → F) : LinearCode F (Fin (2 * k)) :=
  systematicCode (Matrix.circulant a)

/-- Defining equation for `doubleCirculantCode`. -/
theorem doubleCirculantCode_def (a : Fin k → F) :
    doubleCirculantCode a = systematicCode (Matrix.circulant a) := rfl

/-- `doubleCirculantCode a` equals the $2$-circulant code `tCirculantCode (fun _ ↦ a)`. -/
theorem doubleCirculantCode_eq_tCirculantCode (a : Fin k → F) :
    doubleCirculantCode a = tCirculantCode (t := 2) (fun _ ↦ a) := by
  have hmat : systematicColMatrix (Matrix.circulant a) =
      tCirculantGenMatrix (t := 2) (fun _ ↦ a) := by
    rw [systematicColMatrix_def, tCirculantGenMatrix_def]; congr 1; ext b r c; fin_cases b <;> rfl
  rw [doubleCirculantCode_def, systematicCode_def, tCirculantCode_def, hmat]

@[simp, grind =] theorem mem_doubleCirculantCode_iff {a : Fin k → F} {c : Fin (2 * k) → F} :
    c ∈ doubleCirculantCode a ↔ sndBlock c = Matrix.circulant a *ᵥ fstBlock c :=
  mem_systematicCode_iff

@[simp] theorem finrank_doubleCirculantCode (a : Fin k → F) :
    Module.finrank F (doubleCirculantCode a) = k := finrank_systematicCode (Matrix.circulant a)

/-- A linear code `D : LinearCode F (Fin (t * k))` is a **$t$-circulant code** if `1 ≤ t` and
`D = tCirculantCode a` for some family of circulant first columns `a : Fin (t - 1) → Fin k → F`. -/
def IsTCirculantCode (t : ℕ) {k : ℕ} (D : LinearCode F (Fin (t * k))) : Prop :=
  1 ≤ t ∧ ∃ a : Fin (t - 1) → Fin k → F, D = tCirculantCode a

/-- Defining equation for `IsTCirculantCode`. -/
theorem isTCirculantCode_def (t : ℕ) {k : ℕ} (D : LinearCode F (Fin (t * k))) :
    IsTCirculantCode t D = (1 ≤ t ∧ ∃ a : Fin (t - 1) → Fin k → F, D = tCirculantCode a) := rfl

@[simp, grind =] theorem isTCirculantCode_iff {D : LinearCode F (Fin (t * k))} :
    IsTCirculantCode t D ↔ 1 ≤ t ∧ ∃ a : Fin (t - 1) → Fin k → F, D = tCirculantCode a := Iff.rfl

/-- For `1 ≤ t`, `tCirculantCode a` satisfies `IsTCirculantCode t`. -/
theorem isTCirculantCode_tCirculantCode (ht : 1 ≤ t) (a : Fin (t - 1) → Fin k → F) :
    IsTCirculantCode t (tCirculantCode a) := ⟨ht, a, rfl⟩

/-- Every $t$-circulant code in `Fin (t * k) → F` has dimension `k`. -/
theorem IsTCirculantCode.finrank_eq {D : LinearCode F (Fin (t * k))} (hD : IsTCirculantCode t D) :
    Module.finrank F D = k := by obtain ⟨ht, a, rfl⟩ := hD; exact finrank_tCirculantCode ht a

/-- Equivalence between `IsTCirculantCode t D` and the existence of `t - 1` circulant matrices
`A_1, …, A_{t - 1}` whose stacked matrix with `I_k` column-generates `D` of dimension `k`. -/
theorem isTCirculantCode_iff_exists_circulant_matrices {D : LinearCode F (Fin (t * k))} :
    IsTCirculantCode t D ↔
      1 ≤ t ∧ Module.finrank F D = k ∧
        ∃ A : Fin (t - 1) → Matrix (Fin k) (Fin k) F,
          (∀ i, ∃ a : Fin k → F, A i = Matrix.circulant a) ∧
          IsColGeneratorMatrix D (stackColMatrix fun b : Fin t ↦
            if hb : (b : ℕ) = 0 then 1 else A ⟨(b : ℕ) - 1, by omega⟩) := by
  refine ⟨fun hD ↦ ?_, fun ⟨ht, _, A, hA, hG⟩ ↦ ?_⟩
  · have hdim := hD.finrank_eq; obtain ⟨ht, a, rfl⟩ := hD
    exact ⟨ht, hdim, fun i ↦ Matrix.circulant (a i), fun i ↦ ⟨a i, rfl⟩,
      isColGeneratorMatrix_tCirculantCode a⟩
  · choose a ha using hA; refine ⟨ht, a, ?_⟩
    rw [isColGeneratorMatrix_def, TauCeti.LinearCode.isGeneratorMatrix_def] at hG
    rw [← hG, tCirculantCode_def, tCirculantGenMatrix_def]
    congr 3; ext b r c; by_cases hb : (b : ℕ) = 0 <;> simp [hb, ha]

/-- A linear code `D : LinearCode F (Fin (2 * k))` is a **double-circulant code** if it is a
$2$-circulant code. -/
def IsDoubleCirculantCode (D : LinearCode F (Fin (2 * k))) : Prop := IsTCirculantCode 2 D

/-- Defining equation for `IsDoubleCirculantCode`. -/
theorem isDoubleCirculantCode_def (D : LinearCode F (Fin (2 * k))) :
    IsDoubleCirculantCode D = IsTCirculantCode 2 D := rfl

@[simp, grind =] theorem isDoubleCirculantCode_iff {D : LinearCode F (Fin (2 * k))} :
    IsDoubleCirculantCode D ↔ ∃ a : Fin k → F, D = doubleCirculantCode a := by
  rw [isDoubleCirculantCode_def, isTCirculantCode_iff, and_iff_right (by decide : 1 ≤ 2)]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, by
    rwa [doubleCirculantCode_eq_tCirculantCode] at ha⟩⟩
  rw [ha, doubleCirculantCode_eq_tCirculantCode]
  congr 1; ext i; rw [show i = 0 from Fin.ext (by omega)]

/-- `doubleCirculantCode a` satisfies `IsDoubleCirculantCode`. -/
theorem isDoubleCirculantCode_doubleCirculantCode (a : Fin k → F) :
    IsDoubleCirculantCode (doubleCirculantCode a) := isDoubleCirculantCode_iff.mpr ⟨a, rfl⟩

end TCirculantField

section TWeldonMaps
variable {k : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The encoding $F$-linear map `E →ₗ[F] (Fin (t * k) → F)` of a $t$-Weldon code associated to an
$F$-linear bijection `φ : E ≃ₗ[F] (Fin k → F)` and multipliers `α : Fin (t - 1) → E`, sending `m`
to `(φ m, φ (α_0 * m), …, φ (α_{t - 2} * m))`. -/
def tWeldonLinearMap (t : ℕ) (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E) :
    E →ₗ[F] (Fin (t * k) → F) where
  toFun m := ofBlocks fun b : Fin t ↦
    if hb : (b : ℕ) = 0 then φ m else φ (α ⟨(b : ℕ) - 1, by omega⟩ * m)
  map_add' m₁ m₂ := eq_of_forall_blockSlice_eq fun b ↦ by
    rw [blockSlice_ofBlocks, blockSlice_add, blockSlice_ofBlocks, blockSlice_ofBlocks]
    split_ifs with hb; · exact map_add φ m₁ m₂
    · rw [mul_add, map_add]
  map_smul' c m := eq_of_forall_blockSlice_eq fun b ↦ by
    rw [RingHom.id_apply, blockSlice_ofBlocks, blockSlice_smul, blockSlice_ofBlocks]
    split_ifs with hb; · exact map_smul φ c m
    · rw [Algebra.mul_smul_comm, map_smul]

/-- Evaluation formula for `tWeldonLinearMap t φ α m`. -/
theorem tWeldonLinearMap_apply (t : ℕ) (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E) (m : E) :
    tWeldonLinearMap t φ α m = ofBlocks fun b : Fin t ↦
      if hb : (b : ℕ) = 0 then φ m else φ (α ⟨(b : ℕ) - 1, by omega⟩ * m) := rfl

@[simp, grind =] theorem blockSlice_tWeldonLinearMap_zero {t : ℕ} (ht : 1 ≤ t)
    (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E) (m : E) :
    blockSlice (tWeldonLinearMap t φ α m) ⟨0, ht⟩ = φ m := by simp [tWeldonLinearMap_apply]

@[simp, grind =] theorem blockSlice_tWeldonLinearMap_succ {t : ℕ} (φ : E ≃ₗ[F] (Fin k → F))
    (α : Fin (t - 1) → E) (m : E) (i : Fin (t - 1)) :
    blockSlice (tWeldonLinearMap t φ α m) ⟨(i : ℕ) + 1, by omega⟩ = φ (α i * m) := by
  simp [tWeldonLinearMap_apply]

/-- The **$t$-Weldon code** `LinearMap.range (tWeldonLinearMap t φ α) ≤ Fin (t * k) → F`. -/
def tWeldonCode (t : ℕ) (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E) :
    LinearCode F (Fin (t * k)) := LinearMap.range (tWeldonLinearMap t φ α)

/-- Defining equation for `tWeldonCode`. -/
theorem tWeldonCode_def (t : ℕ) (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E) :
    tWeldonCode t φ α = LinearMap.range (tWeldonLinearMap t φ α) := rfl

@[simp, grind =] theorem mem_tWeldonCode_iff {t : ℕ} {φ : E ≃ₗ[F] (Fin k → F)}
    {α : Fin (t - 1) → E} {c : Fin (t * k) → F} :
    c ∈ tWeldonCode t φ α ↔ ∃ m : E, tWeldonLinearMap t φ α m = c := LinearMap.mem_range

/-- For `1 ≤ t`, `tWeldonLinearMap t φ α` is injective. -/
theorem injective_tWeldonLinearMap {t : ℕ} (ht : 1 ≤ t) (φ : E ≃ₗ[F] (Fin k → F))
    (α : Fin (t - 1) → E) : Function.Injective (tWeldonLinearMap t φ α) := fun _ _ h ↦ by
  have h0 := congrArg (fun w ↦ blockSlice w ⟨0, ht⟩) h
  rw [blockSlice_tWeldonLinearMap_zero, blockSlice_tWeldonLinearMap_zero] at h0
  exact φ.injective h0

@[simp] theorem finrank_tWeldonCode {t : ℕ} (ht : 1 ≤ t) (φ : E ≃ₗ[F] (Fin k → F))
    (α : Fin (t - 1) → E) : Module.finrank F (tWeldonCode t φ α) = k := by
  have heq := LinearEquiv.finrank_eq
    (LinearEquiv.ofInjective (tWeldonLinearMap t φ α) (injective_tWeldonLinearMap ht φ α))
  rw [← tWeldonCode_def, φ.finrank_eq, Module.finrank_fin_fun] at heq; exact heq.symm

/-- For `1 ≤ t`, `tWeldonCode t φ α` contains at least two distinct codewords. -/
theorem nontrivial_tWeldonCode {t : ℕ} (ht : 1 ≤ t) (φ : E ≃ₗ[F] (Fin k → F))
    (α : Fin (t - 1) → E) : (tWeldonCode t φ α : Set (Fin (t * k) → F)).Nontrivial :=
  ⟨0, (tWeldonCode t φ α).zero_mem, tWeldonLinearMap t φ α 1, ⟨1, rfl⟩, fun h0 ↦
    zero_ne_one (injective_tWeldonLinearMap ht φ α ((map_zero _).trans h0))⟩

/-- The **Wozencraft code** in `Fin (2 * k) → F` associated to `φ : E ≃ₗ[F] (Fin k → F)` and
multiplier `α : E`, defined as `tWeldonCode 2 φ (fun _ ↦ α)`. -/
def wozencraftCode (φ : E ≃ₗ[F] (Fin k → F)) (α : E) : LinearCode F (Fin (2 * k)) :=
  tWeldonCode 2 φ (fun _ ↦ α)

/-- Defining equation for `wozencraftCode`. -/
theorem wozencraftCode_def (φ : E ≃ₗ[F] (Fin k → F)) (α : E) :
    wozencraftCode φ α = tWeldonCode 2 φ (fun _ ↦ α) := rfl

/-- Two-block evaluation of `tWeldonLinearMap 2 φ (fun _ ↦ α) m` as `pairBlocks (φ m) (φ (α * m))`.
-/
theorem tWeldonLinearMap_two_apply (φ : E ≃ₗ[F] (Fin k → F)) (α m : E) :
    tWeldonLinearMap 2 φ (fun _ ↦ α) m = pairBlocks (φ m) (φ (α * m)) :=
  eq_of_fstBlock_eq_of_sndBlock_eq
    (by rw [fstBlock_def, fstBlock_pairBlocks]
        exact blockSlice_tWeldonLinearMap_zero (by decide) φ _ m)
    (by rw [sndBlock_def, sndBlock_pairBlocks]; exact blockSlice_tWeldonLinearMap_succ φ _ m 0)

@[simp, grind =] theorem mem_wozencraftCode_iff {φ : E ≃ₗ[F] (Fin k → F)} {α : E}
    {c : Fin (2 * k) → F} :
    c ∈ wozencraftCode φ α ↔ ∃ m : E, pairBlocks (φ m) (φ (α * m)) = c := by
  rw [wozencraftCode_def, mem_tWeldonCode_iff]; simp only [tWeldonLinearMap_two_apply]

@[simp] theorem finrank_wozencraftCode (φ : E ≃ₗ[F] (Fin k → F)) (α : E) :
    Module.finrank F (wozencraftCode φ α) = k := finrank_tWeldonCode (by decide) φ (fun _ ↦ α)

end TWeldonMaps

/-- Transporting `tWeldonCode` across an $F$-algebra isomorphism `e : E₁ ≃ₐ[F] E₂` leaves the
resulting code in `Fin (t * k) → F` unchanged. -/
theorem tWeldonCode_congr_algEquiv (t : ℕ) {k : ℕ} {F E₁ E₂ : Type*} [Field F] [Field E₁]
    [Algebra F E₁] [Field E₂] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) (φ : E₁ ≃ₗ[F] (Fin k → F))
    (α : Fin (t - 1) → E₁) :
    tWeldonCode t (e.symm.toLinearEquiv.trans φ) (fun i ↦ e (α i)) = tWeldonCode t φ α := by
  ext c; rw [mem_tWeldonCode_iff, mem_tWeldonCode_iff]
  refine ⟨fun ⟨m₂, hm₂⟩ ↦ ⟨e.symm m₂, hm₂ ▸ eq_of_forall_blockSlice_eq fun b ↦ ?_⟩,
    fun ⟨m₁, hm₁⟩ ↦ ⟨e m₁, hm₁ ▸ eq_of_forall_blockSlice_eq fun b ↦ ?_⟩⟩
  · simp only [tWeldonLinearMap_apply, blockSlice_ofBlocks, LinearEquiv.trans_apply,
      AlgEquiv.toLinearEquiv_apply]
    split_ifs with hb; · rfl
    · congr 1; rw [map_mul, AlgEquiv.symm_apply_apply]
  · simp only [tWeldonLinearMap_apply, blockSlice_ofBlocks, LinearEquiv.trans_apply,
      AlgEquiv.toLinearEquiv_apply]
    split_ifs with hb; · rw [AlgEquiv.symm_apply_apply]
    · rw [← map_mul, AlgEquiv.symm_apply_apply]

/-- A linear code `W : LinearCode F (Fin (t * k))` (`F : Type u`) is a **$t$-Weldon code** if
`1 ≤ t`, `1 ≤ k`, and `W = tWeldonCode t φ α` for some field extension `E : Type u` over `F`,
$F$-linear bijection `φ : E ≃ₗ[F] (Fin k → F)`, and multipliers `α : Fin (t - 1) → E`. -/
def IsTWeldonCode {F : Type u} [Field F] (t : ℕ) {k : ℕ} (W : LinearCode F (Fin (t * k))) : Prop :=
  1 ≤ t ∧ 1 ≤ k ∧
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E)
      (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E), W = tWeldonCode t φ α

/-- Defining equation for `IsTWeldonCode`. -/
theorem isTWeldonCode_def {F : Type u} [Field F] (t : ℕ) {k : ℕ}
    (W : LinearCode F (Fin (t * k))) :
    IsTWeldonCode t W = (1 ≤ t ∧ 1 ≤ k ∧ ∃ (E : Type u) (_ : Field E) (_ : Algebra F E)
      (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E), W = tWeldonCode t φ α) := rfl

/-- For `1 ≤ t`, `tWeldonCode t φ α` satisfies `IsTWeldonCode t`. -/
theorem isTWeldonCode_tWeldonCode {F E : Type u} [Field F] [Field E] [Algebra F E]
    {t k : ℕ} (ht : 1 ≤ t) (φ : E ≃ₗ[F] (Fin k → F)) (α : Fin (t - 1) → E) :
    IsTWeldonCode t (tWeldonCode t φ α) := by
  have hk : 1 ≤ k := by
    by_contra hk0; obtain rfl : k = 0 := by omega
    exact one_ne_zero (φ.injective (Subsingleton.elim (φ 1) (φ 0)))
  exact ⟨ht, hk, E, inferInstance, inferInstance, φ, α, rfl⟩

/-- Every $t$-Weldon code in `Fin (t * k) → F` has dimension `k`. -/
theorem IsTWeldonCode.finrank_eq {F : Type u} [Field F] {t k : ℕ}
    {W : LinearCode F (Fin (t * k))} (hW : IsTWeldonCode t W) : Module.finrank F W = k := by
  obtain ⟨ht, _, E, _, _, φ, α, rfl⟩ := hW; exact finrank_tWeldonCode ht φ α

/-- A linear code `W : LinearCode F (Fin (2 * k))` is a **Wozencraft code** if it is a $2$-Weldon
code. -/
def IsWozencraftCode {F : Type u} [Field F] {k : ℕ} (W : LinearCode F (Fin (2 * k))) : Prop :=
  IsTWeldonCode 2 W

/-- Defining equation for `IsWozencraftCode`. -/
theorem isWozencraftCode_def {F : Type u} [Field F] {k : ℕ}
    (W : LinearCode F (Fin (2 * k))) : IsWozencraftCode W = IsTWeldonCode 2 W := rfl

@[simp, grind =] theorem isWozencraftCode_iff {F : Type u} [Field F] {k : ℕ}
    {W : LinearCode F (Fin (2 * k))} :
    IsWozencraftCode W ↔ 1 ≤ k ∧ ∃ (E : Type u) (_ : Field E) (_ : Algebra F E)
      (φ : E ≃ₗ[F] (Fin k → F)) (α : E), W = wozencraftCode φ α := by
  rw [isWozencraftCode_def, isTWeldonCode_def, and_iff_right (by decide : 1 ≤ 2)]
  refine and_congr_right fun _ ↦ exists_congr fun E ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun φ ↦
      ⟨fun ⟨α, hW⟩ ↦ ⟨α 0, ?_⟩, fun ⟨α, hW⟩ ↦ ⟨fun _ ↦ α, hW⟩⟩
  rw [hW, wozencraftCode_def]; congr 1; ext i; rw [show i = 0 from Fin.ext (by omega)]

/-- `wozencraftCode φ α` satisfies `IsWozencraftCode`. -/
theorem isWozencraftCode_wozencraftCode {F E : Type u} [Field F] [Field E] [Algebra F E]
    {k : ℕ} (φ : E ≃ₗ[F] (Fin k → F)) (α : E) : IsWozencraftCode (wozencraftCode φ α) :=
  isTWeldonCode_tWeldonCode (by decide) φ (fun _ ↦ α)

private noncomputable def algEquivOfFiniteFieldFinrankEq {F : Type u} {E₁ E₂ : Type*}
    [Field F] [Finite F] [Field E₁] [Algebra F E₁] [Field E₂] [Algebra F E₂]
    {k : ℕ} (hk : 1 ≤ k) (h₁ : Module.finrank F E₁ = k) (h₂ : Module.finrank F E₂ = k) :
    E₁ ≃ₐ[F] E₂ := by
  have _ : Module.Finite F E₁ := Module.finite_of_finrank_pos (by omega)
  have _ : Module.Finite F E₂ := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E₂ := Module.finite_of_finite F
  let ψ : E₁ →ₐ[F] E₂ := Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := E₁) (L := E₂) (by rw [h₁, h₂]))
  have hinj : Function.Injective ψ := ψ.toRingHom.injective
  have hsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap)
      (h₁.trans h₂.symm)).mp hinj
  exact AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩

/-- **Extension-model independence of `IsTWeldonCode` over finite fields**: for any finite field
`F` and fixed degree-`k` extension `E₀` (`1 ≤ t`, `1 ≤ k`), `IsTWeldonCode t W` holds iff
`W = tWeldonCode t φ₀ α₀` for some `φ₀ : E₀ ≃ₗ[F] (Fin k → F)` and `α₀ : Fin (t - 1) → E₀`. -/
theorem isTWeldonCode_iff_of_finrank_eq {F : Type u} {E₀ : Type*} [Field F] [Finite F]
    [Field E₀] [Algebra F E₀] {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hdim : Module.finrank F E₀ = k) {W : LinearCode F (Fin (t * k))} :
    IsTWeldonCode t W ↔
      ∃ (φ₀ : E₀ ≃ₗ[F] (Fin k → F)) (α₀ : Fin (t - 1) → E₀), W = tWeldonCode t φ₀ α₀ := by
  refine ⟨fun ⟨_, _, E, _, _, φ, α, hW⟩ ↦ ?_, fun ⟨φ₀, α₀, hW⟩ ↦ ?_⟩
  · have hdimE : Module.finrank F E = k := by rw [φ.finrank_eq, Module.finrank_fin_fun]
    let e : E ≃ₐ[F] E₀ := algEquivOfFiniteFieldFinrankEq hk hdimE hdim
    exact ⟨e.symm.toLinearEquiv.trans φ, fun i ↦ e (α i),
      hW.trans (tWeldonCode_congr_algEquiv t e φ α).symm⟩
  · let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype E₀ := Fintype.ofEquiv (Fin k → F) φ₀.symm.toEquiv
    let p : F[X] := X ^ Fintype.card E₀ - X
    let E₁ : Type u := p.SplittingField
    let _ : IsSplittingField F E₀ p := FiniteField.isSplittingField_sub E₀ F
    let e : E₀ ≃ₐ[F] E₁ := Polynomial.IsSplittingField.algEquiv E₀ p
    exact ⟨ht, hk, E₁, inferInstance, inferInstance, e.symm.toLinearEquiv.trans φ₀,
      fun i ↦ e (α₀ i), hW.trans (tWeldonCode_congr_algEquiv t e φ₀ α₀).symm⟩

/-- Specialization of `Papers.arxiv_2507_13548.isTWeldonCode_iff_of_finrank_eq` to Wozencraft
codes (`t = 2`). -/
theorem isWozencraftCode_iff_of_finrank_eq {F : Type u} {E₀ : Type*} [Field F] [Finite F]
    [Field E₀] [Algebra F E₀] {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank F E₀ = k)
    {W : LinearCode F (Fin (2 * k))} :
    IsWozencraftCode W ↔ ∃ (φ₀ : E₀ ≃ₗ[F] (Fin k → F)) (α₀ : E₀), W = wozencraftCode φ₀ α₀ := by
  rw [isWozencraftCode_def, isTWeldonCode_iff_of_finrank_eq (by decide) hk hdim]
  refine exists_congr fun φ₀ ↦ ⟨fun ⟨α₀, hW⟩ ↦ ⟨α₀ 0, ?_⟩, fun ⟨α₀, hW⟩ ↦ ⟨fun _ ↦ α₀, hW⟩⟩
  rw [hW, wozencraftCode_def]
  congr 1; ext i; have hi0 : i = 0 := Fin.ext (by omega); rw [hi0]

end CirculantAndWeldonEnsembles

/-! ### 7. Balanced Weight, $(t, d)$-Balanced Codes, and Concrete Benchmark Witnesses -/

section BalancedWeightNonempty

variable {ι κ α : Type*} [Fintype ι] [Fintype α] [Nonempty α] [DecidableEq α]

/-- The **balanced weight** $\min_{a \in \alpha} \#\{i \in \iota \mid w(i) \neq a\}$ of a finite
word `w : ι → α` over a nonempty finite alphabet `α`. -/
def balancedWeight (w : ι → α) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun a : α ↦ #(Finset.univ.filter fun i : ι ↦ w i ≠ a)

/-- Defining equation for `balancedWeight`. -/
theorem balancedWeight_def (w : ι → α) :
    balancedWeight w = Finset.univ.inf' Finset.univ_nonempty
      fun a : α ↦ #(Finset.univ.filter fun i : ι ↦ w i ≠ a) := rfl

/-- `d ≤ balancedWeight w` (`d : ℕ`) iff `w` differs from every symbol `a : α` in at least `d`
coordinates. -/
theorem le_balancedWeight_iff {w : ι → α} {d : ℕ} :
    d ≤ balancedWeight w ↔ ∀ a : α, d ≤ #(Finset.univ.filter fun i : ι ↦ w i ≠ a) := by
  rw [balancedWeight_def, Finset.le_inf'_iff]; simp

/-- `d ≤ (balancedWeight w : ℝ)` (`d : ℝ`) iff `d` bounds every symbol non-agreement count. -/
theorem le_cast_balancedWeight_iff {w : ι → α} {d : ℝ} :
    d ≤ (balancedWeight w : ℝ) ↔ ∀ a : α, d ≤ (#(Finset.univ.filter fun i : ι ↦ w i ≠ a) : ℝ) := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : α ↦ #(Finset.univ.filter fun i : ι ↦ w i ≠ a))
  refine ⟨fun hd a ↦ hd.trans (Nat.cast_le.mpr (Finset.inf'_le _ (Finset.mem_univ a))), fun h ↦ ?_⟩
  rw [balancedWeight_def, ha₀]; exact h a₀

/-- For every symbol `a : α`, `balancedWeight w` is at most `#{i : ι | w i ≠ a}`. -/
theorem balancedWeight_le_card_ne (w : ι → α) (a : α) :
    balancedWeight w ≤ #(Finset.univ.filter fun i : ι ↦ w i ≠ a) :=
  Finset.inf'_le _ (Finset.mem_univ a)

/-- `balancedWeight w` is at most the coordinate count `Fintype.card ι`. -/
theorem balancedWeight_le_card (w : ι → α) : balancedWeight w ≤ Fintype.card ι := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact (balancedWeight_le_card_ne w a).trans (Finset.card_filter_le _ _)

/-- Unconditional additive occurrence-count characterization of `d ≤ balancedWeight w`. -/
theorem le_balancedWeight_iff_card_eq_add_le {w : ι → α} {d : ℕ} :
    d ≤ balancedWeight w ↔
      ∀ a : α, #(Finset.univ.filter fun i : ι ↦ w i = a) + d ≤ Fintype.card ι := by
  rw [le_balancedWeight_iff]; refine forall_congr' fun a ↦ ?_
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i : ι ↦ w i = a)
  rw [Finset.card_univ] at hpart
  change #(Finset.univ.filter fun i : ι ↦ w i = a) +
    #(Finset.univ.filter fun i : ι ↦ w i ≠ a) = Fintype.card ι at hpart
  omega

/-- Guarded occurrence-count characterization (`d ≤ Fintype.card ι`): `d ≤ balancedWeight w` iff
every symbol `a : α` appears at most `Fintype.card ι - d` times in `w`. -/
theorem le_balancedWeight_iff_card_eq_le {w : ι → α} {d : ℕ} (hd : d ≤ Fintype.card ι) :
    d ≤ balancedWeight w ↔
      ∀ a : α, #(Finset.univ.filter fun i : ι ↦ w i = a) ≤ Fintype.card ι - d := by
  rw [le_balancedWeight_iff_card_eq_add_le]; exact forall_congr' fun _ ↦ by omega

@[simp] theorem balancedWeight_comp_equiv [Fintype κ] (w : ι → α) (e : κ ≃ ι) :
    balancedWeight (w ∘ e) = balancedWeight w := by
  have hcard : ∀ a : α, #(Finset.univ.filter fun k : κ ↦ (w ∘ e) k ≠ a) =
      #(Finset.univ.filter fun i : ι ↦ w i ≠ a) := fun a ↦
    Finset.card_bij (fun k _ ↦ e k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩, e.apply_symm_apply i⟩)
  simp_rw [balancedWeight_def, hcard]

end BalancedWeightNonempty

section BalancedWeightZero

/-- Over any alphabet with `0`, `balancedWeight w ≤ hammingNorm w`. -/
theorem balancedWeight_le_hammingNorm {ι α : Type*} [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (w : ι → α) : balancedWeight w ≤ hammingNorm w := balancedWeight_le_card_ne w 0

/-- Over any finite alphabet with `0`, `min (hammingNorm w) (Fintype.card ι - hammingNorm w) ≤
balancedWeight w`, since every zero entry of `w` differs from every nonzero symbol `a ≠ 0`. -/
theorem min_hammingNorm_sub_le_balancedWeight {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] (w : ι → α) :
    min (hammingNorm w) (Fintype.card ι - hammingNorm w) ≤ balancedWeight w := by
  rw [le_balancedWeight_iff]; intro a
  by_cases ha : a = 0
  · subst ha; exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i : ι ↦ w i = 0)
    rw [Finset.card_univ] at hpart
    have hzero : Fintype.card ι - hammingNorm w = #(Finset.univ.filter fun i : ι ↦ w i = 0) := by
      change Fintype.card ι - #(Finset.univ.filter fun i : ι ↦ ¬ w i = 0) = _; omega
    rw [hzero]; exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, fun hwa ↦ ha ((Finset.mem_filter.mp hi).2.symm.trans hwa).symm⟩

/-- Over `ZMod 2`, `balancedWeight w` equals
`min (hammingNorm w) (Fintype.card ι - hammingNorm w)`. -/
@[simp] theorem balancedWeight_zmod_two {ι : Type*} [Fintype ι] (w : ι → ZMod 2) :
    balancedWeight w = min (hammingNorm w) (Fintype.card ι - hammingNorm w) := by
  refine le_antisymm (le_min (balancedWeight_le_hammingNorm w)
    ((balancedWeight_le_card_ne w 1).trans ?_)) (min_hammingNorm_sub_le_balancedWeight w)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i : ι ↦ w i = 0)
  rw [Finset.card_univ] at hpart
  have heq : (Finset.univ.filter fun i : ι ↦ w i ≠ 1) =
      Finset.univ.filter fun i : ι ↦ w i = 0 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ x : ZMod 2, x ≠ 1 ↔ x = 0) (w i)
  rw [heq]; change #(Finset.univ.filter fun i : ι ↦ w i = 0) ≤
    Fintype.card ι - #(Finset.univ.filter fun i : ι ↦ ¬ w i = 0); omega

/-- Subtracting the last entry `w ⟨k - 1, _⟩` from the first `k - 1` entries of `w : Fin k → G`
(`1 ≤ k`) produces a length-`(k - 1)` word of Hamming weight at least `balancedWeight w`. -/
theorem balancedWeight_le_hammingNorm_init_sub_last {k : ℕ} {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (hk : 1 ≤ k) (w : Fin k → G) :
    balancedWeight w ≤
      hammingNorm (fun j : Fin (k - 1) ↦ w ⟨j.1, by omega⟩ - w ⟨k - 1, by omega⟩) := by
  refine (balancedWeight_le_card_ne w (w ⟨k - 1, by omega⟩)).trans (le_of_eq ?_)
  simp only [hammingNorm]; symm
  refine Finset.card_bij (fun (j : Fin (k - 1)) _ ↦ (⟨j.1, by omega⟩ : Fin k))
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, sub_ne_zero.mp (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun i hi ↦ ?_
  have hne : w i ≠ w ⟨k - 1, by omega⟩ := (Finset.mem_filter.mp hi).2
  have hilt : i.1 < k - 1 := by by_contra hge; exact hne (congrArg w (Fin.ext (by dsimp; omega)))
  exact ⟨⟨i.1, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hne⟩, Fin.ext rfl⟩

section BlockBalancedPredicates
variable {ι α : Type*} [Fintype α] [DecidableEq α] [Zero α]

/-- A code `C : Set (ι → α)` is **$d$-balanced** (`d : ℝ`) if every nonzero codeword `c ∈ C`
satisfies `d ≤ (balancedWeight c : ℝ)`. -/
def IsBalancedCode [Fintype ι] (d : ℝ) (C : Set (ι → α)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → d ≤ (balancedWeight c : ℝ)

/-- Defining equation for `IsBalancedCode`. -/
theorem isBalancedCode_def [Fintype ι] (d : ℝ) (C : Set (ι → α)) :
    IsBalancedCode d C = (∀ c ∈ C, c ≠ 0 → d ≤ (balancedWeight c : ℝ)) := rfl

@[simp, grind =] theorem isBalancedCode_iff [Fintype ι] {d : ℝ} {C : Set (ι → α)} :
    IsBalancedCode d C ↔ ∀ c ∈ C, c ≠ 0 → d ≤ (balancedWeight c : ℝ) := Iff.rfl

/-- Monotonicity of `IsBalancedCode` in the balance threshold `d`. -/
theorem IsBalancedCode.mono [Fintype ι] {d₁ d₂ : ℝ} {C : Set (ι → α)} (hd : d₁ ≤ d₂)
    (hC : IsBalancedCode d₂ C) : IsBalancedCode d₁ C := fun c hc hc0 ↦ hd.trans (hC c hc hc0)

/-- Every nonzero codeword of a $d$-balanced code has Hamming weight at least `d`. -/
theorem IsBalancedCode.le_hammingNorm [Fintype ι] {d : ℝ} {C : Set (ι → α)}
    (hC : IsBalancedCode d C) {c : ι → α} (hc : c ∈ C) (hc0 : c ≠ 0) : d ≤ (hammingNorm c : ℝ) :=
  (hC c hc hc0).trans (Nat.cast_le.mpr (balancedWeight_le_hammingNorm c))

/-- A block code `C : Set (Fin (t * k) → α)` is **$(t, d)$-balanced** (`2 ≤ t`, `d : ℝ`) if every
nonzero codeword `c ∈ C` satisfies
`d ≤ hammingNorm (c_0) + ∑_{i = 1}^{t - 1} balancedWeight (c_i)`. -/
def IsBlockBalancedCode (t : ℕ) (d : ℝ) {k : ℕ} (C : Set (Fin (t * k) → α)) : Prop :=
  2 ≤ t ∧ ∀ c ∈ C, c ≠ 0 → d ≤ ∑ b : Fin t,
    if (b : ℕ) = 0 then (hammingNorm (blockSlice c b) : ℝ)
    else (balancedWeight (blockSlice c b) : ℝ)

/-- Defining equation for `IsBlockBalancedCode`. -/
theorem isBlockBalancedCode_def (t : ℕ) (d : ℝ) {k : ℕ} (C : Set (Fin (t * k) → α)) :
    IsBlockBalancedCode t d C = (2 ≤ t ∧ ∀ c ∈ C, c ≠ 0 → d ≤ ∑ b : Fin t,
      if (b : ℕ) = 0 then (hammingNorm (blockSlice c b) : ℝ)
      else (balancedWeight (blockSlice c b) : ℝ)) := rfl

/-- Characterization of `IsBlockBalancedCode` splitting block `0` from `Finset.univ.erase 0`. -/
theorem isBlockBalancedCode_iff_erase_zero {t k : ℕ} {d : ℝ} {C : Set (Fin (t * k) → α)} :
    IsBlockBalancedCode t d C ↔
      ∃ ht : 2 ≤ t, ∀ c ∈ C, c ≠ 0 →
        d ≤ (hammingNorm (blockSlice c ⟨0, by omega⟩) : ℝ) +
          ∑ i ∈ (Finset.univ : Finset (Fin t)).erase ⟨0, by omega⟩,
            (balancedWeight (blockSlice c i) : ℝ) := by
  rw [isBlockBalancedCode_def]
  refine ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun c hc hc0 ↦ (h c hc hc0).trans_eq ?_⟩,
    fun ⟨ht, h⟩ ↦ ⟨ht, fun c hc hc0 ↦ (h c hc hc0).trans_eq ?_⟩⟩
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
    simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0); simp [hi0]
  · symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
    simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0); simp [hi0]

/-- Characterization of `IsBlockBalancedCode` indexing the `t - 1` parity blocks by `Fin (t - 1)`.
-/
theorem isBlockBalancedCode_iff_sum_fin_sub_one {t k : ℕ} {d : ℝ} {C : Set (Fin (t * k) → α)} :
    IsBlockBalancedCode t d C ↔
      ∃ ht : 2 ≤ t, ∀ c ∈ C, c ≠ 0 →
        d ≤ (hammingNorm (blockSlice c ⟨0, by omega⟩) : ℝ) +
          ∑ j : Fin (t - 1), (balancedWeight (blockSlice c ⟨(j : ℕ) + 1, by omega⟩) : ℝ) := by
  rw [isBlockBalancedCode_iff_erase_zero]
  refine exists_congr fun ht ↦ forall₂_congr fun c _ ↦ imp_congr_right fun _ ↦ ?_
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin t)).erase ⟨0, by omega⟩,
        (balancedWeight (blockSlice c i) : ℝ) =
      ∑ j : Fin (t - 1), (balancedWeight (blockSlice c ⟨(j : ℕ) + 1, by omega⟩) : ℝ) := by
    symm; refine Finset.sum_bij
      (fun (j : Fin (t - 1)) _ ↦ (⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ : Fin t))
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ Nat.succ_ne_zero _ (Fin.mk.inj h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h))) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    exact ⟨⟨(i : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [hsum]

@[simp, grind =] theorem isBlockBalancedCode_two_iff {d : ℝ} {k : ℕ} {C : Set (Fin (2 * k) → α)} :
    IsBlockBalancedCode 2 d C ↔
      ∀ c ∈ C, c ≠ 0 → d ≤ (hammingNorm (fstBlock c) : ℝ) + (balancedWeight (sndBlock c) : ℝ) := by
  rw [isBlockBalancedCode_def, and_iff_right (by decide : 2 ≤ 2)]
  simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, fstBlock_def,
    sndBlock_def]

/-- Monotonicity of `IsBlockBalancedCode` in the balance threshold `d`. -/
theorem IsBlockBalancedCode.mono {t k : ℕ} {d₁ d₂ : ℝ} {C : Set (Fin (t * k) → α)} (hd : d₁ ≤ d₂)
    (hC : IsBlockBalancedCode t d₂ C) : IsBlockBalancedCode t d₁ C :=
  ⟨hC.1, fun c hc hc0 ↦ hd.trans (hC.2 c hc hc0)⟩

/-- Every nonzero codeword of a $(t, d)$-balanced code has Hamming weight at least `d`. -/
theorem IsBlockBalancedCode.le_hammingNorm {t k : ℕ} {d : ℝ} {C : Set (Fin (t * k) → α)}
    (hC : IsBlockBalancedCode t d C) {c : Fin (t * k) → α} (hc : c ∈ C) (hc0 : c ≠ 0) :
    d ≤ (hammingNorm c : ℝ) := by
  refine (hC.2 c hc hc0).trans ?_
  rw [hammingNorm_eq_sum_blockSlice c, Nat.cast_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs; · exact le_rfl
  · exact Nat.cast_le.mpr (balancedWeight_le_hammingNorm (blockSlice c b))

end BlockBalancedPredicates

/-- Coordinate reindexing preserves `IsBalancedCode`. -/
theorem isBalancedCode_reindex_iff {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    [Fintype F] [DecidableEq F] {d : ℝ} {C : LinearCode F ι} (e : κ ≃ ι) :
    IsBalancedCode d (reindex C e : Set (κ → F)) ↔ IsBalancedCode d (C : Set (ι → F)) := by
  refine ⟨fun h c hc hc0 ↦ ?_, fun h y hy hy0 ↦ ?_⟩
  · have hce0 : c ∘ e ≠ 0 := fun h0 ↦ hc0 (funext fun i ↦ by simpa using congrFun h0 (e.symm i))
    simpa [balancedWeight_comp_equiv] using h (c ∘ e) (mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩) hce0
  · obtain ⟨c, hc, hcy⟩ := mem_reindex.mp hy; have hy_eq : c ∘ e = y := funext hcy; subst hy_eq
    simpa [balancedWeight_comp_equiv] using h c hc (fun h0 ↦ hy0 (by rw [h0]; rfl))

/-- **Concrete intended-domain witness at $q = 2, k = 3$**: $2 = \lvert \mathbb{F}_2 \rvert$ is a
primitive root modulo the prime $3$, $p_3(X) = 1 + X + X^2 \in \mathbb{F}_2[X]$ is monic and
irreducible, `D = doubleCirculantCode ![1, 1, 0]` is a $[6, 3, 3]_2$ double-circulant code that is
$(2, 2)$-balanced, and over $\mathrm{AdjoinRoot}\, p_3 \simeq \mathbb{F}_4$ the multiplier
$\alpha = [X]$ defines a $[4, 2, 2]_2$ Wozencraft code. -/
theorem doubleCirculant_and_wozencraft_witness_zmod_two :
    Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 3 ∧
      (∑ i ∈ Finset.range 3, (X : (ZMod 2)[X]) ^ i).Monic ∧
      Irreducible (∑ i ∈ Finset.range 3, (X : (ZMod 2)[X]) ^ i) ∧
      (∃ D : LinearCode (ZMod 2) (Fin (2 * 3)),
        IsDoubleCirculantCode D ∧ Module.finrank (ZMod 2) D = 3 ∧
        (D : Set (Fin (2 * 3) → ZMod 2)).hammingMinDist = 3 ∧
        IsBlockBalancedCode 2 2 (D : Set (Fin (2 * 3) → ZMod 2))) ∧
      (∃ W : LinearCode (ZMod 2) (Fin (2 * 2)),
        IsWozencraftCode W ∧ Module.finrank (ZMod 2) W = 2 ∧
        (W : Set (Fin (2 * 2) → ZMod 2)).hammingMinDist = 2) := by
  have hprim : Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 3 := by rw [ZMod.card]; decide
  obtain ⟨hmon, hirr⟩ :=
    irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod (F := ZMod 2) (by decide) hprim
  refine ⟨hprim, hmon, hirr, ?_, ?_⟩
  · let a : Fin 3 → ZMod 2 := ![1, 1, 0]
    let D : LinearCode (ZMod 2) (Fin (2 * 3)) := doubleCirculantCode a
    have hD_nt : D.toAddSubgroup ≠ ⊥ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial_systematicCode (Matrix.circulant a) (by decide)
      exact fun hbot ↦ hxy ((AddSubgroup.mem_bot.mp (hbot ▸ hx)).trans
        (AddSubgroup.mem_bot.mp (hbot ▸ hy)).symm)
    have hbal : IsBlockBalancedCode 2 2 (D : Set (Fin (2 * 3) → ZMod 2)) := by
      rw [isBlockBalancedCode_two_iff]; intro c hc hc0
      have hsnd := mem_doubleCirculantCode_iff.mp hc
      have hfst0 : fstBlock c ≠ 0 := fun h0 ↦ hc0 <|
        eq_of_fstBlock_eq_of_sndBlock_eq h0 (by rw [hsnd, h0, Matrix.mulVec_zero, sndBlock_zero])
      have hcheck : ∀ m : Fin 3 → ZMod 2, m ≠ 0 →
          2 ≤ hammingNorm m +
            balancedWeight (Matrix.circulant (![1, 1, 0] : Fin 3 → ZMod 2) *ᵥ m) := by decide
      rw [hsnd]; exact_mod_cast hcheck (fstBlock c) hfst0
    have hdist : (D : Set (Fin (2 * 3) → ZMod 2)).hammingMinDist = 3 := by
      refine le_antisymm ?_ ?_
      · let c₀ : Fin (2 * 3) → ZMod 2 := pairBlocks ![1, 0, 0] (Matrix.circulant a *ᵥ ![1, 0, 0])
        have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
          have := congrFun (congrArg fstBlock h0) 0; simp [c₀] at this
        exact (Set.hammingMinDist_le_hammingNorm D.zero_mem
          (mem_doubleCirculantCode_iff.mpr (by simp [c₀])) hc₀_ne).trans_eq
            (by rw [hammingNorm_pairBlocks]; decide)
      · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hD_nt]
        intro c hc hc0; have hsnd := mem_doubleCirculantCode_iff.mp (show c ∈ D from hc)
        have hfst0 : fstBlock c ≠ 0 := fun h0 ↦ hc0 <|
          eq_of_fstBlock_eq_of_sndBlock_eq h0 (by rw [hsnd, h0, Matrix.mulVec_zero, sndBlock_zero])
        have hwt : ∀ m : Fin 3 → ZMod 2, m ≠ 0 → 3 ≤ hammingNorm m +
            hammingNorm (Matrix.circulant (![1, 1, 0] : Fin 3 → ZMod 2) *ᵥ m) := by decide
        rw [hammingNorm_eq_fstBlock_add_sndBlock, hsnd]; exact hwt (fstBlock c) hfst0
    exact ⟨D, isDoubleCirculantCode_doubleCirculantCode a, finrank_doubleCirculantCode a,
      hdist, hbal⟩
  · let p₃ : (ZMod 2)[X] := ∑ i ∈ Finset.range 3, (X : (ZMod 2)[X]) ^ i
    have _ : Fact (Irreducible p₃) := ⟨hirr⟩
    let φ := AdjoinRoot.sumRangeXPowCoeffEquiv (ZMod 2) (k := 3) (by decide)
    let α : AdjoinRoot p₃ := AdjoinRoot.mk p₃ X
    let W : LinearCode (ZMod 2) (Fin (2 * 2)) := wozencraftCode φ α
    have hW_nt : W.toAddSubgroup ≠ ⊥ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial_tWeldonCode (t := 2) (by decide) φ (fun _ ↦ α)
      exact fun hbot ↦ hxy ((AddSubgroup.mem_bot.mp (hbot ▸ hx)).trans
        (AddSubgroup.mem_bot.mp (hbot ▸ hy)).symm)
    have hmul_φ : ∀ v : Fin 2 → ZMod 2, φ (α * φ.symm v) = ![v 1, v 0 + v 1] := fun v ↦ by
      have hp₃_eq : p₃ = X ^ 2 + X + 1 := by simp [p₃, Finset.sum_range_succ]; ring
      have hsymm : φ.symm v = AdjoinRoot.mk p₃ (C (v 0) + C (v 1) * X) := by
        dsimp only [φ]; rw [AdjoinRoot.sumRangeXPowCoeffEquiv_symm_apply, Fin.sum_univ_two]
        simp [p₃]
      have hrel : AdjoinRoot.mk p₃ (X * (C (v 0) + C (v 1) * X)) =
          AdjoinRoot.mk p₃ (C (v 1) + C (v 0 + v 1) * X) := by
        rw [AdjoinRoot.mk_eq_mk]; refine ⟨C (v 1), ?_⟩
        have htwo : (2 : (ZMod 2)[X]) = 0 := by
          rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
        rw [hp₃_eq, map_add]
        calc X * (C (v 0) + C (v 1) * X) - (C (v 1) + (C (v 0) + C (v 1)) * X)
            = (X ^ 2 + X + 1) * C (v 1) - 2 * C (v 1) * (X + 1) := by ring
          _ = (X ^ 2 + X + 1) * C (v 1) := by rw [htwo]; ring
      have hdeg_lt : (C (v 1) + C (v 0 + v 1) * X).degree < ((3 - 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_add_le _ _).trans_lt (max_lt
          (Polynomial.degree_C_le.trans_lt (by decide))
          (by simpa using (Polynomial.degree_C_mul_X_pow_le 1 (v 0 + v 1)).trans_lt (by decide)))
      ext j
      change AdjoinRoot.sumRangeXPowCoeffEquiv (ZMod 2) (k := 3) (by decide) (α * φ.symm v) j = _
      rw [hsymm]; dsimp only [α]
      rw [← map_mul, hrel, AdjoinRoot.sumRangeXPowCoeffEquiv_apply_of_degree_lt _ _ hdeg_lt]
      fin_cases j <;> simp
    have hdist : (W : Set (Fin (2 * 2) → ZMod 2)).hammingMinDist = 2 := by
      refine le_antisymm ?_ ?_
      · let c₁ : Fin (2 * 2) → ZMod 2 := pairBlocks (φ (φ.symm ![1, 0])) (φ (α * φ.symm ![1, 0]))
        have hc₁_eq : c₁ = pairBlocks ![1, 0] ![0, 1] := by simp [c₁, hmul_φ]
        have hc₁_ne : c₁ ≠ 0 := by rw [hc₁_eq, ne_eq, pairBlocks_eq_zero_iff]; decide
        exact (Set.hammingMinDist_le_hammingNorm (x := c₁) W.zero_mem
          (mem_wozencraftCode_iff.mpr ⟨φ.symm ![1, 0], rfl⟩) hc₁_ne).trans_eq
            (by rw [hc₁_eq, hammingNorm_pairBlocks]; decide)
      · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hW_nt]
        intro c hc hc0; obtain ⟨m, rfl⟩ := mem_wozencraftCode_iff.mp (show c ∈ W from hc)
        let v : Fin 2 → ZMod 2 := φ m
        have hm_eq : m = φ.symm v := (φ.symm_apply_apply m).symm
        have hv0 : v ≠ 0 := fun h0 ↦ hc0 (by
          rw [hm_eq, h0, map_zero, mul_zero, map_zero, pairBlocks_zero])
        have hwt : ∀ u : Fin 2 → ZMod 2, u ≠ 0 →
            2 ≤ hammingNorm u + hammingNorm (![u 1, u 0 + u 1] : Fin 2 → ZMod 2) := by decide
        rw [hm_eq, LinearEquiv.apply_symm_apply, hmul_φ, hammingNorm_pairBlocks]; exact hwt v hv0
    exact ⟨W, isWozencraftCode_wozencraftCode φ α, finrank_wozencraftCode φ α, hdist⟩

end BalancedWeightZero
end Papers.arxiv_2507_13548
