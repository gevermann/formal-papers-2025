module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Advanced
   MST3 Encryption scheme based on generalized Suzuki 2-groups", arXiv:2504.11804,
   https://arxiv.org/abs/2504.11804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import Papers.arxiv_2504_11804.GeneralizedSuzuki
public import Papers.arxiv_2504_11804.LogSignature

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proposed Full-Group MST3 Encryption Scheme on $A_l(n, \theta)$ and Security Analysis

This module formalizes the main contribution of Gennady Khalimov and Yevgen Kotukh, *Advanced MST3
Encryption scheme based on generalized Suzuki 2-groups* (`arXiv:2504.11804`): the full-group MST3
encryption scheme over $A_l(n, \theta)$ (*PROPOSED APPROACH*, Steps 1–10), its iterative decryption
correctness under both right-cancellation (`D^{(k)} * (y₃^{(k-1)})⁻¹`, Steps 8–9) and
left-cancellation (`(y₃^{(k-1)})⁻¹ * D^{(k)}`, *COMPUTATIONAL VALIDATION* Steps 9, 11, 13, 15),
its security analysis (*SECURITY ANALYSIS*, Attacks 1–4, and *CONCLUSION*), and its canonical
instantiation as a `Cslib.Crypto.Protocols.ExplicitCoinPKE` satisfying `DeltaCorrect 0` and
`GammaSpread (n * l : ℝ)`.

## Main definitions

* `Papers.arxiv_2504_11804.ProposedKeyPair`: full-group key generation data (`β_k`, `α_k`,
  chaining elements `t_{i(k)}`, derived `γ_k`, and key permutation `π`) of Steps 1–6.
* `Papers.arxiv_2504_11804.ProposedCiphertext`, `Papers.arxiv_2504_11804.proposedEncrypt`:
  full-group ciphertext `(y₁, y₂, y₃) = (α'(π(R)) · x, γ'(R), α'(R))` of Steps 6–7.
* `Papers.arxiv_2504_11804.proposedDecryptRight`, `Papers.arxiv_2504_11804.proposedDecryptLeft`:
  iterative key-peeling decryption using right-cancellation and left-cancellation respectively.
* `Papers.arxiv_2504_11804.proposedExplicitCoinPKE`: canonical `CslibFrontier`
  `ExplicitCoinPKE` instantiation with uniform randomness over `key.KeyIndex`.

## Main results

* `Papers.arxiv_2504_11804.proposed_step_invariant_right` and
  `Papers.arxiv_2504_11804.proposed_step_invariant_left`: at step `k < l`, `D^{*(k)}` vanishes
  in all coordinates `< k` and equals `β_k(R_k)` in coordinate `k`.
* `Papers.arxiv_2504_11804.proposedDecryptRight_correct` and
  `Papers.arxiv_2504_11804.proposedDecryptLeft_correct`: exact recovery of both `R` and any
  message `x ∈ A_l(R, θ)` over an arbitrary commutative ring `R` and endomorphism `θ`.
* `Papers.arxiv_2504_11804.proposed_y2_y3_injective` and
  `Papers.arxiv_2504_11804.proposedEncrypt_injective`: unconditional injectivity of `(y₂, y₃)` in
  `R` and of `(y₁, y₂, y₃)` in `(x, R)`.
* `Papers.arxiv_2504_11804.attack1_sensitivity`, `attack2_sensitivity`, `attack3_sensitivity`,
  `attack_first_coord_coupling`, `attack4_noncentral_card`, `security_complexity_improvement`:
  formalization of Attacks 1–4 and the complexity gain over the basic scheme.
* `Papers.arxiv_2504_11804.proposedExplicitCoinPKE_deltaCorrect_zero` and
  `Papers.arxiv_2504_11804.proposedExplicitCoinPKE_gammaSpread`: `0`-correctness and
  `n * l`-bit ciphertext spreadness via `Cslib.Crypto.Protocols.ExplicitCoinPKE`.
-/

public section

namespace Papers.arxiv_2504_11804

open GenSuzuki

section ProposedMST3

/-- Key pair for the proposed full-group MST3 encryption scheme on $A_l(R, \theta)$
(`arXiv:2504.11804`, *PROPOSED APPROACH*, Steps 1–6). -/
public structure ProposedKeyPair (R : Type*) [CommRing R] (l : ℕ) (θ : R →+* R) where
  /-- Tame additive logarithmic signatures `β_k` of `(R, +)`, embedded at coordinate `k`. -/
  beta : Fin l → TameAddLogSignature R
  /-- Full-group random covers `α_k` of matching block types `(r_{1(k)}, ..., r_{s(k)})`. -/
  alphaEntry : (k : Fin l) → (i : Fin (beta k).len) → Fin ((beta k).blockSize i) → GenSuzuki R l θ
  /-- Chaining elements `t_{0(k)}, ..., t_{s(k)} ∈ A_l(R, θ)`. -/
  t : (k : Fin l) → Fin ((beta k).len + 1) → GenSuzuki R l θ
  /-- Inter-block chaining relation `t_{s(w)} = t_{0(w+1)}` (Step 4). -/
  chain : ∀ (k : ℕ) (hk : k + 1 < l),
    t ⟨k, by omega⟩ (Fin.last _) = t ⟨k + 1, hk⟩ 0
  /-- Public key-binding mapping `π : R ↦ R'` (Step 6). -/
  perm : ((k : Fin l) → (beta k).toAddCover.Index) → ((k : Fin l) → (beta k).toAddCover.Index)

/-- Ciphertext `(y₁, y₂, y₃)` of the proposed full-group MST3 scheme (*ENCRYPTION STAGE*,
Step 7). -/
@[ext]
public structure ProposedCiphertext (R : Type*) [Semiring R] (l : ℕ) (θ : R →+* R) where
  /-- Masked message `y₁ = α'(π(R)) · x`. -/
  y₁ : GenSuzuki R l θ
  /-- Blinded randomness commitment `y₂ = γ'(R)`. -/
  y₂ : GenSuzuki R l θ
  /-- Unblinded cover evaluation `y₃ = α'(R)`. -/
  y₃ : GenSuzuki R l θ

variable {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}

namespace ProposedKeyPair

/-- Joint randomness multi-index `R = (R₁, ..., R_l)` for a `ProposedKeyPair`. -/
public abbrev KeyIndex (key : ProposedKeyPair R l θ) : Type :=
  (k : Fin l) → (key.beta k).toAddCover.Index

/-- Side-condition of Step 2: every coordinate of every random cover entry `a_{i, j, (k)}` is
nonzero (`a_{ij(k)}^{(v)} ∈ F_q \ {0}`). -/
@[expose]
public def HasNonzeroAlphaEntries (key : ProposedKeyPair R l θ) : Prop :=
  ∀ (k : Fin l) (i : Fin (key.beta k).len) (j : Fin ((key.beta k).blockSize i)) (v : Fin l),
    (key.alphaEntry k i j).coords v ≠ 0

/-- Side-condition of Step 3: every chaining element `t_{i(k)}` lies outside the center `Z(G)`. -/
@[expose]
public def HasNonCentralChain (key : ProposedKeyPair R l θ) : Prop :=
  ∀ (k : Fin l) (i : Fin ((key.beta k).len + 1)),
    key.t k i ∉ Subgroup.center (GenSuzuki R l θ)

/-- Side-condition of Step 6: the key-binding map `π` is a bijection on `KeyIndex`. -/
@[expose]
public def HasBijectivePerm (key : ProposedKeyPair R l θ) : Prop :=
  Function.Bijective key.perm

/-- The public random cover `α_k` (Step 2). -/
@[expose]
public def alphaCover (key : ProposedKeyPair R l θ) (k : Fin l) : Cover (GenSuzuki R l θ) where
  len := (key.beta k).len
  blockSize := (key.beta k).blockSize
  entry := key.alphaEntry k

/-- Single embedded logarithmic-signature entry `(b_{i, j})_k = S(0, ..., b_{i,j} at k, ..., 0)`
(Step 1). -/
@[expose]
public def betaEntry (key : ProposedKeyPair R l θ) (k : Fin l)
    (i : Fin (key.beta k).len) (j : Fin ((key.beta k).blockSize i)) : GenSuzuki R l θ :=
  coordEmbed k ((key.beta k).entry i j)

/-- The public blinded cover `γ_k` with entries `t_{i-1}⁻¹ * (a_{i,j})_k * (b_{i,j})_k * t_i`
(Step 5). -/
@[expose]
public def gammaCover (key : ProposedKeyPair R l θ) (k : Fin l) : Cover (GenSuzuki R l θ) where
  len := (key.beta k).len
  blockSize := (key.beta k).blockSize
  entry i j :=
    (key.t k i.castSucc)⁻¹ * (key.alphaEntry k i j * key.betaEntry k i j) * key.t k i.succ

/-- Suffix product `∏_{w = k₀}^{l-1} α_w'(R_w)`. -/
@[expose]
public def evalAlphaFrom (key : ProposedKeyPair R l θ) (k₀ : ℕ) (idx : key.KeyIndex) :
    GenSuzuki R l θ :=
  (((List.finRange l).drop k₀).map fun k => (key.alphaCover k).eval (idx k)).prod

/-- Full cover product `α'(R) = ∏_{w=0}^{l-1} α_w'(R_w)`. -/
@[expose]
public def evalAlphaAll (key : ProposedKeyPair R l θ) (idx : key.KeyIndex) :
    GenSuzuki R l θ :=
  key.evalAlphaFrom 0 idx

/-- Suffix product `∏_{w = k₀}^{l-1} γ_w'(R_w)`. -/
@[expose]
public def evalGammaFrom (key : ProposedKeyPair R l θ) (k₀ : ℕ) (idx : key.KeyIndex) :
    GenSuzuki R l θ :=
  (((List.finRange l).drop k₀).map fun k => (key.gammaCover k).eval (idx k)).prod

/-- Full blinded cover product `γ'(R) = ∏_{w=0}^{l-1} γ_w'(R_w)`. -/
@[expose]
public def evalGammaAll (key : ProposedKeyPair R l θ) (idx : key.KeyIndex) :
    GenSuzuki R l θ :=
  key.evalGammaFrom 0 idx

/-- Flattened list of pairs `(a_{i, j, (w)}, b_{i, j, (w)})` over the suffix `w = k₀, ..., l - 1`.
-/
private def suffixPairs (key : ProposedKeyPair R l θ) (k₀ : ℕ) (idx : key.KeyIndex) :
    List (GenSuzuki R l θ × GenSuzuki R l θ) :=
  ((List.finRange l).drop k₀).flatMap fun k =>
    List.ofFn fun i : Fin (key.beta k).len =>
      (key.alphaEntry k i (idx k i), key.betaEntry k i (idx k i))

private theorem list_prod_flatMap {α G : Type*} [Monoid G] (L : List α) (f : α → List G) :
    (L.flatMap f).prod = (L.map fun a => (f a).prod).prod := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ih]

private theorem suffixPairs_prod_fst (key : ProposedKeyPair R l θ) (k₀ : ℕ) (idx : key.KeyIndex) :
    ((key.suffixPairs k₀ idx).map Prod.fst).prod = key.evalAlphaFrom k₀ idx := by
  unfold suffixPairs evalAlphaFrom
  rw [List.map_flatMap, list_prod_flatMap]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [List.map_ofFn]
  rfl

private theorem suffixPairs_prod_mul (key : ProposedKeyPair R l θ) {k₀ : ℕ} (hk₀ : k₀ < l)
    (idx : key.KeyIndex) :
    ((key.suffixPairs k₀ idx).map fun p => p.1 * p.2).prod =
      key.t ⟨k₀, hk₀⟩ 0 * key.evalGammaFrom k₀ idx *
        (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹ := by
  have htele := suffix_chained_conj_cancel (G := GenSuzuki R l θ) hk₀
    (fun k => (key.beta k).len) key.t
    (fun k i => key.alphaEntry k i (idx k i) * key.betaEntry k i (idx k i))
    key.chain
  have hbody : key.t ⟨k₀, hk₀⟩ 0 * key.evalGammaFrom k₀ idx *
      (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹ =
      (((List.finRange l).drop k₀).map fun k =>
        (List.ofFn fun i : Fin (key.beta k).len =>
          key.alphaEntry k i (idx k i) * key.betaEntry k i (idx k i)).prod).prod := htele
  rw [hbody]
  unfold suffixPairs
  rw [List.map_flatMap, list_prod_flatMap]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [List.map_ofFn]
  rfl

private theorem suffixPairs_vanish_below (key : ProposedKeyPair R l θ) (k₀ : ℕ)
    (idx : key.KeyIndex) :
    ∀ p ∈ key.suffixPairs k₀ idx, ∀ j : Fin l, j.1 < k₀ → p.2.coords j = 0 := by
  intro p hp j hj
  unfold suffixPairs at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨k, hk_mem, hp_k⟩
  rw [List.mem_iff_getElem] at hk_mem
  rcases hk_mem with ⟨u, hu, hk_eq⟩
  rw [List.mem_ofFn] at hp_k
  rcases hp_k with ⟨i, rfl⟩
  have hk_val : k.1 = k₀ + u := by
    rw [← hk_eq]
    simp
  have hne : j ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    omega
  simp [betaEntry, coordEmbed_coords, hne]

private theorem suffixPairs_sum_coord (key : ProposedKeyPair R l θ) {k₀ : ℕ} (hk₀ : k₀ < l)
    (idx : key.KeyIndex) :
    ((key.suffixPairs k₀ idx).map fun p => p.2.coords ⟨k₀, hk₀⟩).sum =
      (key.beta ⟨k₀, hk₀⟩).toAddCover.eval (idx ⟨k₀, hk₀⟩) := by
  unfold suffixPairs
  have hdrop : (List.finRange l).drop k₀ = ⟨k₀, hk₀⟩ :: (List.finRange l).drop (k₀ + 1) := by
    rw [← List.cons_getElem_drop_succ (h := by simp [hk₀])]
    simp
  rw [hdrop, List.flatMap_cons, List.map_append, List.sum_append]
  have hhead : ((List.ofFn fun i : Fin (key.beta ⟨k₀, hk₀⟩).len =>
      (key.alphaEntry ⟨k₀, hk₀⟩ i (idx ⟨k₀, hk₀⟩ i),
       key.betaEntry ⟨k₀, hk₀⟩ i (idx ⟨k₀, hk₀⟩ i))).map
      fun p => p.2.coords ⟨k₀, hk₀⟩).sum =
      (key.beta ⟨k₀, hk₀⟩).toAddCover.eval (idx ⟨k₀, hk₀⟩) := by
    rw [List.map_ofFn, AddCover.eval_eq_sum, Fin.sum_ofFn]
    simp [betaEntry]
  have htail : ((((List.finRange l).drop (k₀ + 1)).flatMap fun k =>
      List.ofFn fun i : Fin (key.beta k).len =>
        (key.alphaEntry k i (idx k i), key.betaEntry k i (idx k i))).map
      fun p => p.2.coords ⟨k₀, hk₀⟩).sum = 0 := by
    refine List.sum_eq_zero fun v hv => ?_
    rw [List.mem_map] at hv
    rcases hv with ⟨p, hp, rfl⟩
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨k, hk_mem, hp_k⟩
    rw [List.mem_iff_getElem] at hk_mem
    rcases hk_mem with ⟨u, hu, hk_eq⟩
    rw [List.mem_ofFn] at hp_k
    rcases hp_k with ⟨i, rfl⟩
    have hk_val : k.1 = k₀ + 1 + u := by
      rw [← hk_eq]
      simp
    have hne : (⟨k₀, hk₀⟩ : Fin l) ≠ k := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp [betaEntry, coordEmbed_coords, hne]
  rw [hhead, htail, add_zero]

/-- Core step invariant for right-cancellation (`D^{(k₀)} * (y₃^{(k₀)})⁻¹`, *DECRYPTION STAGE*
Steps 8–9): all coordinates `< k₀` vanish and coordinate `k₀` equals `β_{k₀}(R_{k₀})`. -/
public theorem proposed_step_invariant_right (key : ProposedKeyPair R l θ) {k₀ : ℕ} (hk₀ : k₀ < l)
    (idx : key.KeyIndex) :
    let D := key.t ⟨k₀, hk₀⟩ 0 * key.evalGammaFrom k₀ idx *
      (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹
    let DStar := D * (key.evalAlphaFrom k₀ idx)⁻¹
    (∀ j : Fin l, j.1 < k₀ → DStar.coords j = 0) ∧
    DStar.coords ⟨k₀, hk₀⟩ = (key.beta ⟨k₀, hk₀⟩).toAddCover.eval (idx ⟨k₀, hk₀⟩) := by
  dsimp only
  rw [← key.suffixPairs_prod_mul hk₀ idx, ← key.suffixPairs_prod_fst k₀ idx]
  have h := right_cancel_prod_coords (key.suffixPairs k₀ idx)
    (key.suffixPairs_vanish_below k₀ idx)
  refine ⟨h.1, ?_⟩
  rw [h.2 hk₀, key.suffixPairs_sum_coord hk₀ idx]

/-- Core step invariant for left-cancellation (`(y₃^{(k₀)})⁻¹ * D^{(k₀)}`, *COMPUTATIONAL
VALIDATION* Steps 9, 11, 13, 15): all coordinates `< k₀` vanish and coordinate `k₀` equals
`β_{k₀}(R_{k₀})`. -/
public theorem proposed_step_invariant_left (key : ProposedKeyPair R l θ) {k₀ : ℕ} (hk₀ : k₀ < l)
    (idx : key.KeyIndex) :
    let D := key.t ⟨k₀, hk₀⟩ 0 * key.evalGammaFrom k₀ idx *
      (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹
    let DStar := (key.evalAlphaFrom k₀ idx)⁻¹ * D
    (∀ j : Fin l, j.1 < k₀ → DStar.coords j = 0) ∧
    DStar.coords ⟨k₀, hk₀⟩ = (key.beta ⟨k₀, hk₀⟩).toAddCover.eval (idx ⟨k₀, hk₀⟩) := by
  dsimp only
  rw [← key.suffixPairs_prod_mul hk₀ idx, ← key.suffixPairs_prod_fst k₀ idx]
  have h := left_cancel_prod_coords (key.suffixPairs k₀ idx)
    (key.suffixPairs_vanish_below k₀ idx)
  refine ⟨h.1, ?_⟩
  rw [h.2 hk₀, key.suffixPairs_sum_coord hk₀ idx]

/-- Exact first coordinate of `D^{(1)} = t_{0(1)} · y₂ · t_{s(l)}⁻¹` (Formalization Note on
line 187 of `arXiv:2504.11804`): `(D^{(1)})_0` equals the sum over *all* `k ∈ Fin l` of
`(α_k'(R_k))_0` plus `β_0(R_0)`, not only the `k = 0` block. -/
public theorem D1_first_coord_eq (key : ProposedKeyPair R l θ) [NeZero l] (idx : key.KeyIndex) :
    have h0 : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
    (key.t ⟨0, h0⟩ 0 * key.evalGammaAll idx * (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹).coords
      ⟨0, h0⟩ =
      (∑ k : Fin l, ((key.alphaCover k).eval (idx k)).coords ⟨0, h0⟩) +
        (key.beta ⟨0, h0⟩).toAddCover.eval (idx ⟨0, h0⟩) := by
  intro h0
  change (key.t ⟨0, h0⟩ 0 * key.evalGammaFrom 0 idx *
    (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹).coords ⟨0, h0⟩ = _
  rw [← key.suffixPairs_prod_mul h0 idx]
  have hprod := (list_prod_mul_coords_of_vanish_below (key.suffixPairs 0 idx)
    (key.suffixPairs_vanish_below 0 idx)).2 h0
  rw [hprod, key.suffixPairs_prod_fst 0 idx, key.suffixPairs_sum_coord h0 idx]
  congr 1
  unfold evalAlphaFrom
  rw [List.drop_zero]
  have hadd : ∀ L : List (GenSuzuki R l θ),
      L.prod.coords ⟨0, h0⟩ = (L.map fun g => g.coords ⟨0, h0⟩).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a b ih =>
      have hzero : (⟨0, h0⟩ : Fin l) = 0 := Fin.ext (by simp)
      rw [List.prod_cons, hzero, mul_coords_zero, ← hzero, ih, List.map_cons, List.sum_cons]
  rw [hadd, List.map_map]
  have hfn : (List.finRange l).map ((fun g : GenSuzuki R l θ => g.coords ⟨0, h0⟩) ∘
      fun k => (key.alphaCover k).eval (idx k)) =
      List.ofFn (fun k : Fin l => ((key.alphaCover k).eval (idx k)).coords ⟨0, h0⟩) := by
    rw [List.ofFn_eq_map]
    rfl
  rw [hfn, Fin.sum_ofFn]

/-- Exact first coordinate of `D^{(2)} = t_{0(2)} · y₂^{(1)} · t_{s(l)}⁻¹` (Formalization Note on
line 205 of `arXiv:2504.11804`): `(D^{(2)})_0` equals `(y₃^{(1)})_0`, which is generally nonzero
before cancellation with `(y₃^{(1)})⁻¹` (as confirmed by line 331 of the paper's own validation). -/
public theorem D2_first_coord_eq (key : ProposedKeyPair R l θ) (hl : 2 ≤ l) (idx : key.KeyIndex) :
    (key.t ⟨1, by omega⟩ 0 * key.evalGammaFrom 1 idx *
      (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹).coords ⟨0, by omega⟩ =
      (key.evalAlphaFrom 1 idx).coords ⟨0, by omega⟩ := by
  rw [← key.suffixPairs_prod_mul (by omega : 1 < l) idx, ← key.suffixPairs_prod_fst 1 idx]
  exact (list_prod_mul_coords_of_vanish_below (key.suffixPairs 1 idx)
    (key.suffixPairs_vanish_below 1 idx)).1 ⟨0, by omega⟩ (by dsimp only; omega)

/-- First coordinate of `(key.alphaCover k).eval idx` equals the sum of its block first
coordinates. -/
public theorem alphaCover_eval_coords_zero [NeZero l] (key : ProposedKeyPair R l θ)
    (k : Fin l) (idx : (key.beta k).toAddCover.Index) :
    ((key.alphaCover k).eval idx).coords 0 =
      (List.ofFn fun i : Fin (key.beta k).len => (key.alphaEntry k i (idx i)).coords 0).sum := by
  have hadd : ∀ L : List (GenSuzuki R l θ), L.prod.coords 0 = (L.map fun g => g.coords 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a b ih => rw [List.prod_cons, mul_coords_zero, ih, List.map_cons, List.sum_cons]
  change (List.ofFn fun i : Fin (key.beta k).len => key.alphaEntry k i (idx i)).prod.coords 0 = _
  rw [hadd, List.map_ofFn]
  rfl

/-- First coordinate of `key.evalAlphaFrom k₀ idx` equals the sum of block first coordinates
from `k₀` onward. -/
public theorem evalAlphaFrom_coords_zero [NeZero l] (key : ProposedKeyPair R l θ)
    (k₀ : ℕ) (idx : key.KeyIndex) :
    (key.evalAlphaFrom k₀ idx).coords 0 =
      (((List.finRange l).drop k₀).map fun k =>
        ((key.alphaCover k).eval (idx k)).coords 0).sum := by
  have hadd : ∀ L : List (GenSuzuki R l θ), L.prod.coords 0 = (L.map fun g => g.coords 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a b ih => rw [List.prod_cons, mul_coords_zero, ih, List.map_cons, List.sum_cons]
  unfold evalAlphaFrom
  rw [hadd, List.map_map]
  rfl

end ProposedKeyPair

/-- Full-group MST3 encryption (`arXiv:2504.11804`, *ENCRYPTION STAGE*, Steps 6–7). -/
@[expose]
public def proposedEncrypt (key : ProposedKeyPair R l θ) (x : GenSuzuki R l θ)
    (idx : key.KeyIndex) : ProposedCiphertext R l θ :=
  ⟨key.evalAlphaAll (key.perm idx) * x, key.evalGammaAll idx, key.evalAlphaAll idx⟩

/-- Recursive suffix key-recovery loop parameterized by cancellation side (`useLeft = false` for
`D * y₃⁻¹` as in Steps 8–9; `useLeft = true` for `y₃⁻¹ * D` as in Computational Validation
Steps 9, 11, 13, 15). -/
public def proposedDecryptSuffix (useLeft : Bool) (key : ProposedKeyPair R l θ) (k : ℕ)
    (y₂ y₃ : GenSuzuki R l θ) :
    (w : Fin l) → k ≤ w.1 → (key.beta w).toAddCover.Index :=
  if hk : k < l then
    let D := key.t ⟨k, hk⟩ 0 * y₂ * (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹
    let DStar := if useLeft then y₃⁻¹ * D else D * y₃⁻¹
    let rk := (key.beta ⟨k, hk⟩).factor (DStar.coords ⟨k, hk⟩)
    let y₂' := ((key.gammaCover ⟨k, hk⟩).eval rk)⁻¹ * y₂
    let y₃' := ((key.alphaCover ⟨k, hk⟩).eval rk)⁻¹ * y₃
    let rest := proposedDecryptSuffix useLeft key (k + 1) y₂' y₃'
    fun w hw =>
      if hwk : w.1 = k then
        have hfin : (⟨k, hk⟩ : Fin l) = w := by ext; exact hwk.symm
        hfin ▸ rk
      else
        rest w (by omega)
  else
    fun w hw => absurd w.2 (by omega)
termination_by l - k

/-- Recover `R = (R₁, ..., R_l)` using right-cancellation `D * y₃⁻¹` (Steps 8–9). -/
public def proposedDecryptKeysRight (key : ProposedKeyPair R l θ)
    (c : ProposedCiphertext R l θ) : key.KeyIndex :=
  fun w => proposedDecryptSuffix false key 0 c.y₂ c.y₃ w (Nat.zero_le w.1)

/-- Recover `R = (R₁, ..., R_l)` using left-cancellation `y₃⁻¹ * D` (Validation Steps 9–16). -/
public def proposedDecryptKeysLeft (key : ProposedKeyPair R l θ)
    (c : ProposedCiphertext R l θ) : key.KeyIndex :=
  fun w => proposedDecryptSuffix true key 0 c.y₂ c.y₃ w (Nat.zero_le w.1)

/-- Full-group MST3 decryption via right-cancellation (Steps 8–10):
recover `R`, compute `R' = π(R)`, and return `α'(R')⁻¹ · y₁`. -/
public def proposedDecryptRight (key : ProposedKeyPair R l θ)
    (c : ProposedCiphertext R l θ) : GenSuzuki R l θ :=
  (key.evalAlphaAll (key.perm (proposedDecryptKeysRight key c)))⁻¹ * c.y₁

/-- Full-group MST3 decryption via left-cancellation (Validation Steps 9–17). -/
public def proposedDecryptLeft (key : ProposedKeyPair R l θ)
    (c : ProposedCiphertext R l θ) : GenSuzuki R l θ :=
  (key.evalAlphaAll (key.perm (proposedDecryptKeysLeft key c)))⁻¹ * c.y₁

private theorem proposedDecryptSuffix_correct (useLeft : Bool) (key : ProposedKeyPair R l θ)
    (idx : key.KeyIndex) :
    ∀ d k, d = l - k → ∀ w (hw : k ≤ w.1),
      proposedDecryptSuffix useLeft key k (key.evalGammaFrom k idx) (key.evalAlphaFrom k idx)
        w hw = idx w := by
  intro d
  induction d with
  | zero => intro k hd w hw; omega
  | succ d ih =>
    intro k hd w hw
    have hk : k < l := by omega
    rw [proposedDecryptSuffix]
    simp only [hk, ↓reduceDIte]
    have hcoord :
        (if useLeft then
          (key.evalAlphaFrom k idx)⁻¹ *
            (key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
              (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹)
        else
          (key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
            (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹) *
            (key.evalAlphaFrom k idx)⁻¹).coords ⟨k, hk⟩ =
        (key.beta ⟨k, hk⟩).toAddCover.eval (idx ⟨k, hk⟩) := by
      cases useLeft
      · exact (key.proposed_step_invariant_right hk idx).2
      · exact (key.proposed_step_invariant_left hk idx).2
    have hrk : (key.beta ⟨k, hk⟩).factor
        ((if useLeft then
          (key.evalAlphaFrom k idx)⁻¹ *
            (key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
              (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹)
        else
          (key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
            (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹) *
            (key.evalAlphaFrom k idx)⁻¹).coords ⟨k, hk⟩) = idx ⟨k, hk⟩ := by
      rw [hcoord, (key.beta ⟨k, hk⟩).factor_eval]
    let rk := (key.beta ⟨k, hk⟩).factor
        ((if useLeft then
          (key.evalAlphaFrom k idx)⁻¹ *
            (key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
              (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹)
        else
          (key.t ⟨k, hk⟩ 0 * key.evalGammaFrom k idx *
            (key.t ⟨l - 1, by omega⟩ (Fin.last _))⁻¹) *
            (key.evalAlphaFrom k idx)⁻¹).coords ⟨k, hk⟩)
    change (if hwk : w.1 = k then
      (by ext; exact hwk.symm : (⟨k, hk⟩ : Fin l) = w) ▸ rk
      else
        proposedDecryptSuffix useLeft key (k + 1)
          (((key.gammaCover ⟨k, hk⟩).eval rk)⁻¹ * key.evalGammaFrom k idx)
          (((key.alphaCover ⟨k, hk⟩).eval rk)⁻¹ * key.evalAlphaFrom k idx) w (by omega)) = idx w
    have hrk' : rk = idx ⟨k, hk⟩ := hrk
    rw [hrk']
    by_cases hwk : w.1 = k
    · simp only [hwk, ↓reduceDIte]
      have hfin : (⟨k, hk⟩ : Fin l) = w := by ext; exact hwk.symm
      subst hfin
      rfl
    · simp only [hwk, ↓reduceDIte]
      have hdrop : (List.finRange l).drop k =
          ⟨k, hk⟩ :: (List.finRange l).drop (k + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp [hk])]
        simp
      have hpeel2 : ((key.gammaCover ⟨k, hk⟩).eval (idx ⟨k, hk⟩))⁻¹ *
          key.evalGammaFrom k idx = key.evalGammaFrom (k + 1) idx := by
        unfold ProposedKeyPair.evalGammaFrom
        rw [hdrop, List.map_cons, List.prod_cons]
        group
      have hpeel3 : ((key.alphaCover ⟨k, hk⟩).eval (idx ⟨k, hk⟩))⁻¹ *
          key.evalAlphaFrom k idx = key.evalAlphaFrom (k + 1) idx := by
        unfold ProposedKeyPair.evalAlphaFrom
        rw [hdrop, List.map_cons, List.prod_cons]
        group
      rw [hpeel2, hpeel3]
      exact ih (k + 1) (by omega) w (by omega)

/-- Main Decryption Correctness Theorem (right-cancellation, *DECRYPTION STAGE*, Steps 8–10):
for every `ProposedKeyPair`, every full-group plaintext `x ∈ A_l(R, θ)`, and every randomness
`idx`, right-cancellation decryption recovers both `idx` and `x` unconditionally. -/
public theorem proposedDecryptRight_correct (key : ProposedKeyPair R l θ)
    (x : GenSuzuki R l θ) (idx : key.KeyIndex) :
    proposedDecryptKeysRight key (proposedEncrypt key x idx) = idx ∧
    proposedDecryptRight key (proposedEncrypt key x idx) = x := by
  have hkeys : proposedDecryptKeysRight key (proposedEncrypt key x idx) = idx := by
    funext w
    exact proposedDecryptSuffix_correct false key idx l 0 (Nat.sub_zero l).symm w (Nat.zero_le w.1)
  refine ⟨hkeys, ?_⟩
  unfold proposedDecryptRight
  rw [hkeys]
  unfold proposedEncrypt
  group

/-- Main Decryption Correctness Theorem (left-cancellation, *COMPUTATIONAL VALIDATION*,
Steps 9–17): left-cancellation decryption recovers both `idx` and `x` unconditionally. -/
public theorem proposedDecryptLeft_correct (key : ProposedKeyPair R l θ)
    (x : GenSuzuki R l θ) (idx : key.KeyIndex) :
    proposedDecryptKeysLeft key (proposedEncrypt key x idx) = idx ∧
    proposedDecryptLeft key (proposedEncrypt key x idx) = x := by
  have hkeys : proposedDecryptKeysLeft key (proposedEncrypt key x idx) = idx := by
    funext w
    exact proposedDecryptSuffix_correct true key idx l 0 (Nat.sub_zero l).symm w (Nat.zero_le w.1)
  refine ⟨hkeys, ?_⟩
  unfold proposedDecryptLeft
  rw [hkeys]
  unfold proposedEncrypt
  group

/-- Unconditional injectivity of `(y₂, y₃) = (γ'(R), α'(R))` in the randomness `R`: no two
distinct randomness tuples can produce the same `(y₂, y₃)` pair. -/
public theorem proposed_y2_y3_injective (key : ProposedKeyPair R l θ) :
    Function.Injective fun idx : key.KeyIndex => (key.evalGammaAll idx, key.evalAlphaAll idx) := by
  intro idx₁ idx₂ h
  have hy2 : key.evalGammaAll idx₁ = key.evalGammaAll idx₂ := congrArg Prod.fst h
  have hy3 : key.evalAlphaAll idx₁ = key.evalAlphaAll idx₂ := congrArg Prod.snd h
  have h1 := (proposedDecryptRight_correct key 1 idx₁).1
  have h2 := (proposedDecryptRight_correct key 1 idx₂).1
  have hsame : proposedDecryptKeysRight key (proposedEncrypt key 1 idx₁) =
      proposedDecryptKeysRight key (proposedEncrypt key 1 idx₂) := by
    unfold proposedDecryptKeysRight proposedEncrypt
    rw [hy2, hy3]
  rw [h1, h2] at hsame
  exact hsame

/-- Unconditional injectivity of full-group encryption `(x, R) ↦ (y₁, y₂, y₃)`. -/
public theorem proposedEncrypt_injective (key : ProposedKeyPair R l θ) :
    Function.Injective fun p : GenSuzuki R l θ × key.KeyIndex =>
      proposedEncrypt key p.1 p.2 := by
  intro ⟨x₁, idx₁⟩ ⟨x₂, idx₂⟩ h
  dsimp only at h
  have hidx : idx₁ = idx₂ := by
    have h1 := (proposedDecryptRight_correct key x₁ idx₁).1
    have h2 := (proposedDecryptRight_correct key x₂ idx₂).1
    rw [h] at h1
    exact h1.symm.trans h2
  have hx : x₁ = x₂ := by
    have h1 := (proposedDecryptRight_correct key x₁ idx₁).2
    have h2 := (proposedDecryptRight_correct key x₂ idx₂).2
    rw [h] at h1
    exact h1.symm.trans h2
  exact Prod.ext hx hidx

end ProposedMST3

section SecurityAnalysis

variable {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}

/-- Helper: changing a single factor at index `k` in an ordered `List.finRange l` product changes
the full product whenever the new factor differs from the old factor (by group cancellation). -/
private theorem finRange_prod_ne_of_single_change {G : Type*} [Group G] {l : ℕ}
    (f g : Fin l → G) (k : Fin l) (hdiff : f k ≠ g k)
    (hother : ∀ j : Fin l, j ≠ k → f j = g j) :
    ((List.finRange l).map f).prod ≠ ((List.finRange l).map g).prod := by
  have hsplit : List.finRange l =
      (List.finRange l).take k.1 ++ k :: (List.finRange l).drop (k.1 + 1) := by
    have h1 := List.take_append_drop k.1 (List.finRange l)
    have h2 : (List.finRange l).drop k.1 = k :: (List.finRange l).drop (k.1 + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp)]
      simp
    rw [← h2]
    exact h1.symm
  have hpre : ((List.finRange l).take k.1).map f = ((List.finRange l).take k.1).map g := by
    refine List.map_congr_left fun j hj => hother j ?_
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨i, hi, hj_eq⟩
    have hj_val : j.1 = i := by
      rw [← hj_eq]
      simp
    have hlen : ((List.finRange l).take k.1).length = k.1 := by simp [Nat.le_of_lt k.2]
    intro hfin
    have hv := congrArg Fin.val hfin
    omega
  have hsuf : ((List.finRange l).drop (k.1 + 1)).map f =
      ((List.finRange l).drop (k.1 + 1)).map g := by
    refine List.map_congr_left fun j hj => hother j ?_
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨i, hi, hj_eq⟩
    have hj_val : j.1 = k.1 + 1 + i := by
      rw [← hj_eq]
      simp
    intro hfin
    have hv := congrArg Fin.val hfin
    omega
  rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      List.map_append, List.map_cons, List.prod_append, List.prod_cons, hpre, hsuf]
  intro heq
  exact hdiff (mul_right_cancel (mul_left_cancel heq))

/-- Attack 1 sensitivity (*SECURITY ANALYSIS*, Attack 1): for any known plaintext `x` and
randomness tuple `R'`, changing a single block `R'_k` so that `α_k'(R'_k)` changes strictly alters
ciphertext component `y₁ = α'(R') · x`. -/
public theorem attack1_sensitivity (key : ProposedKeyPair R l θ) (x : GenSuzuki R l θ)
    (idx₁ idx₂ : key.KeyIndex) (k : Fin l)
    (hdiff : (key.alphaCover k).eval (idx₁ k) ≠ (key.alphaCover k).eval (idx₂ k))
    (hother : ∀ j : Fin l, j ≠ k → idx₁ j = idx₂ j) :
    key.evalAlphaAll idx₁ * x ≠ key.evalAlphaAll idx₂ * x := by
  intro heq
  have hα : key.evalAlphaAll idx₁ = key.evalAlphaAll idx₂ := mul_right_cancel heq
  exact finRange_prod_ne_of_single_change
    (fun j => (key.alphaCover j).eval (idx₁ j))
    (fun j => (key.alphaCover j).eval (idx₂ j))
    k hdiff (fun j hj => by rw [hother j hj])
    (by simpa [ProposedKeyPair.evalAlphaAll, ProposedKeyPair.evalAlphaFrom] using hα)

/-- Attack 2 sensitivity (*SECURITY ANALYSIS*, Attack 2): changing a single block `R_k` so that
`γ_k'(R_k)` changes strictly alters ciphertext component `y₂ = γ'(R)`. -/
public theorem attack2_sensitivity (key : ProposedKeyPair R l θ)
    (idx₁ idx₂ : key.KeyIndex) (k : Fin l)
    (hdiff : (key.gammaCover k).eval (idx₁ k) ≠ (key.gammaCover k).eval (idx₂ k))
    (hother : ∀ j : Fin l, j ≠ k → idx₁ j = idx₂ j) :
    key.evalGammaAll idx₁ ≠ key.evalGammaAll idx₂ :=
  finRange_prod_ne_of_single_change
    (fun j => (key.gammaCover j).eval (idx₁ j))
    (fun j => (key.gammaCover j).eval (idx₂ j))
    k hdiff (fun j hj => by rw [hother j hj])

/-- Attack 3 sensitivity (*SECURITY ANALYSIS*, Attack 3): changing a single block `R_k` so that
`α_k'(R_k)` changes strictly alters ciphertext component `y₃ = α'(R)`. -/
public theorem attack3_sensitivity (key : ProposedKeyPair R l θ)
    (idx₁ idx₂ : key.KeyIndex) (k : Fin l)
    (hdiff : (key.alphaCover k).eval (idx₁ k) ≠ (key.alphaCover k).eval (idx₂ k))
    (hother : ∀ j : Fin l, j ≠ k → idx₁ j = idx₂ j) :
    key.evalAlphaAll idx₁ ≠ key.evalAlphaAll idx₂ :=
  finRange_prod_ne_of_single_change
    (fun j => (key.alphaCover j).eval (idx₁ j))
    (fun j => (key.alphaCover j).eval (idx₂ j))
    k hdiff (fun j hj => by rw [hother j hj])

/-- First-coordinate coupling (*SECURITY ANALYSIS*, Attacks 1–3 vs. *BASIC APPROACH*):
changing *any* single block `k ∈ Fin l` in `idx` whose first coordinate `(α_k'(R_k))_0` changes
strictly changes coordinate `0` of `y₃ = α'(R)`, preventing the coordinate-by-coordinate decoupling
that enabled the `(l/2) q` sequential attack on the basic scheme. -/
public theorem attack_first_coord_coupling (key : ProposedKeyPair R l θ) [NeZero l]
    (idx₁ idx₂ : key.KeyIndex) (k : Fin l)
    (hdiff : ((key.alphaCover k).eval (idx₁ k)).coords ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩ ≠
      ((key.alphaCover k).eval (idx₂ k)).coords ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)
    (hother : ∀ j : Fin l, j ≠ k → idx₁ j = idx₂ j) :
    (key.evalAlphaAll idx₁).coords ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩ ≠
      (key.evalAlphaAll idx₂).coords ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩ := by
  have h0 : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hsum : ∀ idx : key.KeyIndex,
      (key.evalAlphaAll idx).coords ⟨0, h0⟩ =
        ∑ j : Fin l, ((key.alphaCover j).eval (idx j)).coords ⟨0, h0⟩ := by
    intro idx
    unfold ProposedKeyPair.evalAlphaAll ProposedKeyPair.evalAlphaFrom
    rw [List.drop_zero]
    have hadd : ∀ L : List (GenSuzuki R l θ),
        L.prod.coords ⟨0, h0⟩ = (L.map fun g => g.coords ⟨0, h0⟩).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons a b ih =>
        have hzero : (⟨0, h0⟩ : Fin l) = 0 := Fin.ext (by simp)
        rw [List.prod_cons, hzero, mul_coords_zero, ← hzero, ih, List.map_cons, List.sum_cons]
    rw [hadd, List.map_map]
    have hfn : (List.finRange l).map ((fun g : GenSuzuki R l θ => g.coords ⟨0, h0⟩) ∘
        fun j => (key.alphaCover j).eval (idx j)) =
        List.ofFn (fun j : Fin l => ((key.alphaCover j).eval (idx j)).coords ⟨0, h0⟩) := by
      rw [List.ofFn_eq_map]; rfl
    rw [hfn, Fin.sum_ofFn]
  rw [hsum idx₁, hsum idx₂]
  intro heq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at heq
  have hrest :
      ∑ j ∈ Finset.univ.erase k, ((key.alphaCover j).eval (idx₁ j)).coords ⟨0, h0⟩ =
      ∑ j ∈ Finset.univ.erase k, ((key.alphaCover j).eval (idx₂ j)).coords ⟨0, h0⟩ :=
    Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
  rw [hrest] at heq
  exact hdiff (add_right_cancel heq)

/-- Brute-force key-space cardinality for Attacks 1–3 (*SECURITY ANALYSIS*):
`|KeyIndex| = |R|^l = q^l`. -/
public theorem proposedKeySpace_card [Fintype R] (key : ProposedKeyPair R l θ) :
    Fintype.card key.KeyIndex = (Fintype.card R) ^ l := by
  have hterm : ∀ k : Fin l, Fintype.card ((key.beta k).toAddCover.Index) = Fintype.card R := by
    intro k
    rw [AddCover.card_index, ← (key.beta k).card_eq_totalSize]
  simp [ProposedKeyPair.KeyIndex, Fintype.card_pi, hterm]

/-- Attack 4 non-central chaining space cardinality (*SECURITY ANALYSIS*, Attack 4):
over a finite field `F` with `1 ≤ l` and `∀ 1 ≤ m < l, θ^[m] ≠ id`, the center has order `|F|`
while the full group has order `|F|^l`, leaving `|F|^l - |F|` non-central elements `G \ Z(G)`. -/
public theorem attack4_noncentral_card {F : Type*} [Field F] [Fintype F] {l : ℕ} {θ : F →+* F}
    (hl : 1 ≤ l) (hθ : ∀ m : ℕ, 1 ≤ m → m < l → ∃ x : F, θ^[m] x ≠ x) :
    Nat.card { g : GenSuzuki F l θ // g ∉ Subgroup.center (GenSuzuki F l θ) } =
      (Fintype.card F) ^ l - Fintype.card F := by
  classical
  have hcenter : Subgroup.center (GenSuzuki F l θ) = lastCoordSubgroup F l θ :=
    (center_eq_lastCoordSubgroup_iff hl).mpr hθ
  have hcard_Z : Fintype.card (Subgroup.center (GenSuzuki F l θ)) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, hcenter, card_lastCoordSubgroup hl]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, card_eq, hcard_Z]

/-- Quantitative security and message-space gain of the proposed scheme over the basic scheme
(*SECURITY ANALYSIS* and *CONCLUSION*): for `l ≥ 2` and `q ≥ 2`, `q < q^l`, `q^(l/2) < q^l`, and
`(l / 2) * q < q^l`. -/
public theorem security_complexity_improvement {l q : ℕ} (hl : 2 ≤ l) (hq : 2 ≤ q) :
    q < q ^ l ∧ q ^ (l / 2) < q ^ l ∧ (l / 2) * q < q ^ l := by
  have hq1 : 1 < q := by omega
  have h1 : q < q ^ l := by
    simpa [pow_one] using Nat.pow_lt_pow_right hq1 (by omega : 1 < l)
  have h2 : q ^ (l / 2) < q ^ l := Nat.pow_lt_pow_right hq1 (by omega : l / 2 < l)
  have h3 : (l / 2) * q < q ^ l := by
    have hpow : l / 2 < q ^ (l - 1) := by
      have hlin : l - 1 < 2 ^ (l - 1) := Nat.lt_two_pow_self
      have hmono : 2 ^ (l - 1) ≤ q ^ (l - 1) := Nat.pow_le_pow_left hq (l - 1)
      omega
    calc
      (l / 2) * q < q ^ (l - 1) * q := Nat.mul_lt_mul_of_pos_right hpow (by omega)
      _ = q ^ (l - 1 + 1) := (pow_succ q (l - 1)).symm
      _ = q ^ l := by congr 1; omega
  exact ⟨h1, h2, h3⟩

end SecurityAnalysis

section CslibExplicitCoinBridge

open Cslib Cslib.Crypto.Protocols

/-- Canonical `CslibFrontier` `ExplicitCoinPKE` instantiation of the proposed full-group MST3
encryption scheme for a fixed valid key pair (or key-generation sampler supported on valid key
pairs) with uniform randomness `ProbComp.uniform key.KeyIndex`. -/
public noncomputable def proposedExplicitCoinPKE {R : Type} [CommRing R] [Nonempty R]
    {l : ℕ} {θ : R →+* R} (key : ProposedKeyPair R l θ) :
    ExplicitCoinPKE Unit Unit (GenSuzuki R l θ) key.KeyIndex (ProposedCiphertext R l θ) where
  keyGen := pure ((), ())
  sampleCoins :=
    have : Nonempty key.KeyIndex := by
      refine ⟨fun k => (key.beta k).factor (Classical.arbitrary R)⟩
    ProbComp.uniform key.KeyIndex
  encDet := fun _ m r => proposedEncrypt key m r
  dec := fun _ c => some (proposedDecryptRight key c)

/-- The proposed full-group MST3 scheme is `0`-correct (`DeltaCorrect 0`) in the canonical
`Cslib.Crypto.Protocols.ExplicitCoinPKE` framework. -/
public theorem proposedExplicitCoinPKE_deltaCorrect_zero {R : Type} [CommRing R] [Fintype R]
    [Nonempty R] {l : ℕ} {θ : R →+* R} (key : ProposedKeyPair R l θ) :
    (proposedExplicitCoinPKE key).DeltaCorrect 0 := by
  have : Nonempty (GenSuzuki R l θ) := ⟨1⟩
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect _ ?_
  intro _ _ _ m r _
  change some (proposedDecryptRight key (proposedEncrypt key m r)) = some m
  rw [(proposedDecryptRight_correct key m r).2]

/-- The proposed full-group MST3 scheme over a finite ring `R` of cardinality `2 ^ n` satisfies
`(n * l)`-bit ciphertext spreadness (`GammaSpread (n * l : ℝ)`) under uniform randomness in
`Cslib.Crypto.Protocols.ExplicitCoinPKE`, directly reflecting the `q^l = 2^{nl}` brute-force bound
of Attacks 1–3. -/
public theorem proposedExplicitCoinPKE_gammaSpread {R : Type} [CommRing R] [Fintype R] [Nonempty R]
    {l n : ℕ} {θ : R →+* R} (hcard : Fintype.card R = 2 ^ n) (key : ProposedKeyPair R l θ) :
    (proposedExplicitCoinPKE key).GammaSpread (n * l : ℝ) := by
  have hne : Nonempty key.KeyIndex := ⟨fun k => (key.beta k).factor (Classical.arbitrary R)⟩
  intro _ _ _ m c
  change ((ProbComp.eval (ProbComp.uniform key.KeyIndex)).toOuterMeasure
    {r | proposedEncrypt key m r = c}).toReal ≤ (2 : ℝ) ^ (-(n * l : ℝ))
  rw [ProbComp.eval_uniform]
  have hcard_idx : Fintype.card key.KeyIndex = 2 ^ (n * l) := by
    rw [proposedKeySpace_card, hcard, ← pow_mul]
  have hsub : {r : key.KeyIndex | proposedEncrypt key m r = c}.Subsingleton := by
    intro r₁ hr₁ r₂ hr₂
    have heq : proposedEncrypt key m r₁ = proposedEncrypt key m r₂ :=
      Eq.trans hr₁ hr₂.symm
    exact congrArg Prod.snd (proposedEncrypt_injective key (a₁ := (m, r₁)) (a₂ := (m, r₂)) heq)
  rcases hsub.eq_empty_or_singleton with hemp | ⟨r₀, hsing⟩
  · rw [hemp]
    have hempty : (Cslib.Probability.PMF.uniformOfFintype key.KeyIndex).toOuterMeasure ∅ = 0 := by
      simp
    rw [hempty, ENNReal.toReal_zero]
    positivity
  · rw [hsing, _root_.PMF.toOuterMeasure_apply_singleton,
      Cslib.Probability.PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_idx]
    have hpow : (2 : ℝ) ^ (-(n * l : ℝ)) = ((2 ^ (n * l) : ℕ) : ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Nat.cast_mul, Real.rpow_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hpow]

end CslibExplicitCoinBridge

end Papers.arxiv_2504_11804
