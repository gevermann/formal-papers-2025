module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v1), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2511_06003.Defs
public import Papers.arxiv_2511_06003.Privacy
public import Papers.arxiv_2511_06003.RankHan

import Mathlib.Tactic

/-!
# Capacity Achievability Conditions for Basic, Robust, Byzantine, and Colluding PIR

This module formalizes **Sections 5.3, 5.5, and 5.6** of Miki and Matsushima,
*"Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval with
Adversarial Servers"* (`arXiv:2511.06003v1`):

* **Linear Response Entropy vs. Matrix Rank Bridge** (Section 5.3, lines 656–673; Section 5.5,
  lines 902–935):
  `pmfShannonEntropyReal_serverUnknownResponse_eq_rank_mul_log`,
  `pmfShannonEntropyReal_subsetUnknownResponse_eq_rank_mul_log`,
  `pmfShannonEntropyReal_stackedUnknownResponse_eq_rank_mul_log`,
  `pmfShannonEntropyReal_subsetUnknownResponse_eq_sum_iff_rank_eq`,
  `pmfShannonEntropyReal_stackedUnknownResponse_eq_sum_iff_rank_eq`,
  `pmfShannonEntropyReal_subsetUnknownResponse_eq_stacked_iff_rank_eq`, and the expected download
  rank bridge `expectedServerDownloadRank` /
  `downloadRate_expectedServerDownloadRank_eq_condEntropy`.
* **Section 5.3 — Lemma 4 and Theorem 3**:
  - `LinearPIRQuery.SatisfiesBasicCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesAdversarialCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesRobustCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesByzantineCapacityRankCondition`: literal rank conditions
    Eqs. `\label{lemma4-1}`–`\label{lemma4-2}`, (43)–(44), (48)–(49), and (53)–(54).
  - `LinearPIRQuery.SatisfiesRepairedBasicCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesRepairedAdversarialCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesRepairedRobustCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesRepairedByzantineCapacityRankCondition`: repaired rank conditions
    requiring equality across all servers rather than only the maximum, with `.to_literal`
    implications and `LinearPIRQuery.restrictServers` server-subset restriction.
  - Rate upper-bound chains (`robustRate_le_of_subset_sum_le`,
    `byzantineRate_le_of_uniform_server_entropy`); the full Sun–Jafar converse and repaired
    necessary-and-sufficient characterizations for Basic, Robust, Byzantine, and Colluding PIR are
    proved in `Papers.arxiv_2511_06003.CapacityConverse`.
* **Section 5.5 — Colluding Capacity Rank Conditions (Theorem 5)**:
  - `LinearPIRQuery.SatisfiesColludingCapacityRankCondition`,
    `LinearPIRQuery.SatisfiesUniformColludingInterferenceRankCondition`, and
    `LinearPIRQuery.SatisfiesRepairedColludingCapacityRankCondition` (with `.to_literal` and
    `satisfiesRepairedColludingCapacityRankCondition_one_iff`).
* **Section 5.6 — Summary Tables 1 and 2**:
  - `SatisfiesTable1Conditions` and `SatisfiesTable2Conditions`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06003

open Matrix InformationTheory
open scoped BigOperators ENNReal

/-! ## Submatrix Rank Inequalities on Canonical Query Carriers -/

namespace LinearPIRQuery

section SubmatrixRankInequalities

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]

omit [CommSemiring R] [StrongRankCondition R] in
/-- The subset query matrix $Q_{\mathcal{T}}[\mathcal{I}]$ is a row submatrix of the stacked query
matrix $Q_{1:S}[\mathcal{I}]$. -/
theorem subsetSubmatrix_eq_submatrix_stackedSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S)) (I : Finset (Fin M)) :
    Q.subsetSubmatrix T I =
      (Q.stackedSubmatrix I).submatrix (fun jr : SubsetRow ℓ T ↦ ⟨jr.1.1, jr.2⟩) id :=
  rfl

omit [CommSemiring R] [StrongRankCondition R] in
/-- For $j \in \mathcal{T}$, the single-server query matrix $Q_j[\mathcal{I}]$ is a row submatrix
of $Q_{\mathcal{T}}[\mathcal{I}]$. -/
theorem serverSubmatrix_eq_submatrix_subsetSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) {T : Finset (Fin S)} {j : Fin S} (hj : j ∈ T)
    (I : Finset (Fin M)) :
    Q.serverSubmatrix j I =
      (Q.subsetSubmatrix T I).submatrix (fun r : Fin (ℓ j) ↦ ⟨⟨j, hj⟩, r⟩) id :=
  rfl

omit [CommSemiring R] [StrongRankCondition R] in
/-- The single-server query matrix $Q_j[\mathcal{I}]$ is a row submatrix of the stacked query
matrix $Q_{1:S}[\mathcal{I}]$. -/
theorem serverSubmatrix_eq_submatrix_stackedSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) (I : Finset (Fin M)) :
    Q.serverSubmatrix j I =
      (Q.stackedSubmatrix I).submatrix (fun r : Fin (ℓ j) ↦ ⟨j, r⟩) id :=
  rfl

/-- Restricting from all $S$ servers to a subset $\mathcal{T} \subseteq [1:S]$ does not increase
the query matrix rank:
$\mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}] \le \mathrm{rank}\ Q_{1:S}[\mathcal{I}]$. -/
theorem rank_subsetSubmatrix_le_rank_stackedSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S)) (I : Finset (Fin M)) :
    (Q.subsetSubmatrix T I).rank ≤ (Q.stackedSubmatrix I).rank := by
  rw [subsetSubmatrix_eq_submatrix_stackedSubmatrix]
  exact Matrix.rank_submatrix_le _ _ _

/-- For any server $j \in \mathcal{T}$,
$\mathrm{rank}\ Q_j[\mathcal{I}] \le \mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}]$. -/
theorem rank_serverSubmatrix_le_rank_subsetSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) {T : Finset (Fin S)} {j : Fin S} (hj : j ∈ T)
    (I : Finset (Fin M)) :
    (Q.serverSubmatrix j I).rank ≤ (Q.subsetSubmatrix T I).rank := by
  rw [serverSubmatrix_eq_submatrix_subsetSubmatrix Q hj I]
  exact Matrix.rank_submatrix_le _ _ _

/-- For any server $j \in [1:S]$,
$\mathrm{rank}\ Q_j[\mathcal{I}] \le \mathrm{rank}\ Q_{1:S}[\mathcal{I}]$. -/
theorem rank_serverSubmatrix_le_rank_stackedSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) (I : Finset (Fin M)) :
    (Q.serverSubmatrix j I).rank ≤ (Q.stackedSubmatrix I).rank := by
  rw [serverSubmatrix_eq_submatrix_stackedSubmatrix]
  exact Matrix.rank_submatrix_le _ _ _

/-- The supremum of $\mathrm{rank}\ Q_j[\mathcal{I}]$ over all $j \in [1:S]$ is at most
$\mathrm{rank}\ Q_{1:S}[\mathcal{I}]$. -/
theorem sup_rank_serverSubmatrix_le_rank_stackedSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) (I : Finset (Fin M)) :
    (Finset.univ.sup fun j : Fin S ↦ (Q.serverSubmatrix j I).rank) ≤
      (Q.stackedSubmatrix I).rank :=
  Finset.sup_le fun j _ ↦ Q.rank_serverSubmatrix_le_rank_stackedSubmatrix j I

/-- The supremum of $\mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}]$ over any family of server subsets
is at most $\mathrm{rank}\ Q_{1:S}[\mathcal{I}]$. -/
theorem sup_rank_subsetSubmatrix_le_rank_stackedSubmatrix
    (Q : LinearPIRQuery S M Lw ℓ R) (𝓕 : Finset (Finset (Fin S))) (I : Finset (Fin M)) :
    (𝓕.sup fun T : Finset (Fin S) ↦ (Q.subsetSubmatrix T I).rank) ≤
      (Q.stackedSubmatrix I).rank :=
  Finset.sup_le fun T _ ↦ Q.rank_subsetSubmatrix_le_rank_stackedSubmatrix T I

end SubmatrixRankInequalities

end LinearPIRQuery

/-! ## Linear Response Conditional Entropy vs. Matrix Rank Bridge

In Section 5.3 (lines 658–673) and Section 5.5 (lines 904–935), the server responses for a fixed
query matrix realization $Q = Q_{1:S}^{(m)}$ decompose as
$$X_{\kappa}^{(m)} = Q_{\kappa}^{(m)}[\bar{\mathcal{I}}] W_{\bar{\mathcal{I}}} +
  Q_{\kappa}^{(m)}[\mathcal{I}] W_{\mathcal{I}}.$$
When $W_{\bar{\mathcal{I}}}$ and $Q_{1:S}^{(m)}$ are conditioned upon, the known additive offset
$Q_{\kappa}^{(m)}[\bar{\mathcal{I}}] W_{\bar{\mathcal{I}}}$ is constant, and the conditional
distribution of $X_{\kappa}^{(m)}$ is a translation of the linear pushforward
$W_{\mathcal{I}} \mapsto Q_{\kappa}^{(m)}[\mathcal{I}] W_{\mathcal{I}}$ of the uniform distribution
on $W_{\mathcal{I}} \in (\mathcal{I} \times \mathrm{Fin}\ L_w \to K)$. Its Shannon entropy equals
$\mathrm{rank}(Q_{\kappa}^{(m)}[\mathcal{I}]) \cdot \log |K|$. -/

section ResponseEntropyRankBridge

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- For a linear map $f : V \to_K W$ between finite vector spaces over a finite field $K$, the
pushforward of the uniform distribution on $V$ under $f$ coincides with the pushforward of the
uniform distribution on $\mathrm{range}(f)$ under the subtype inclusion. -/
theorem pmf_map_linearMap_uniformFintype
    [Finite K] {V W : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Finite W] (f : V →ₗ[K] W)
    [Fintype (LinearMap.range f)] :
    (PMF.uniformFintype V).map f =
      (PMF.uniformFintype (LinearMap.range f)).map Subtype.val := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype W := Fintype.ofFinite W
  have hcard_V :
      Fintype.card V =
        Fintype.card (LinearMap.range f) * Fintype.card (LinearMap.ker f) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := V),
      Module.card_eq_pow_finrank (K := K) (V := LinearMap.range f),
      Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker f),
      ← pow_add, LinearMap.finrank_range_add_finrank_ker]
  ext w
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  simp only [PMF.uniformFintype_apply]
  by_cases hw : w ∈ LinearMap.range f
  · rcases hw with ⟨v₀, rfl⟩
    have hRHS :
        (∑ a : LinearMap.range f,
          if f v₀ = (a : W) then (Fintype.card (LinearMap.range f) : ℝ≥0∞)⁻¹ else 0) =
          (Fintype.card (LinearMap.range f) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_eq_single (⟨f v₀, ⟨v₀, rfl⟩⟩ : LinearMap.range f)]
      · simp
      · intro b _ hb
        have hne : f v₀ ≠ (b : W) := fun h ↦ hb (Subtype.ext h.symm)
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hRHS]
    let Sset : Finset V := Finset.univ.filter fun v : V ↦ f v = f v₀
    have hLHS :
        (∑ v : V, if f v₀ = f v then (Fintype.card V : ℝ≥0∞)⁻¹ else 0) =
          (Sset.card : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_subset (Finset.subset_univ Sset)]
      · trans (∑ _v ∈ Sset, (Fintype.card V : ℝ≥0∞)⁻¹)
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hfv : f v₀ = f v := by
            simpa [Sset, eq_comm] using hv
          simp [hfv]
        · rw [Finset.sum_const, nsmul_eq_mul]
      · intro v _ hv
        have hfv : ¬(f v₀ = f v) := by
          simpa [Sset, eq_comm] using hv
        simp [hfv]
    have hcard_S : Sset.card = Fintype.card (LinearMap.ker f) := by
      rw [← Fintype.card_coe Sset]
      refine Fintype.card_congr
        { toFun := fun v ↦ ⟨v.1 - v₀, ?_⟩
          invFun := fun z ↦ ⟨v₀ + z.1, ?_⟩
          left_inv := fun v ↦ Subtype.ext (add_sub_cancel v₀ v.1)
          right_inv := fun z ↦ Subtype.ext (add_sub_cancel_left v₀ z.1) }
      · have hfv : f v.1 = f v₀ := (Finset.mem_filter.mp v.2).2
        simp [LinearMap.mem_ker, map_sub, hfv]
      · simp [Sset, LinearMap.mem_ker.mp z.2]
    rw [hLHS, hcard_S, hcard_V, Nat.cast_mul]
    have hker_ne_zero : (Fintype.card (LinearMap.ker f) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hker_ne_top : (Fintype.card (LinearMap.ker f) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv (Or.inr hker_ne_top) (Or.inr hker_ne_zero), ← mul_assoc,
      mul_comm (Fintype.card (LinearMap.ker f) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hker_ne_zero hker_ne_top, mul_one]
  · have hLHS :
        (∑ v : V, if w = f v then (Fintype.card V : ℝ≥0∞)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : w ≠ f v := fun h ↦ hw ⟨v, h.symm⟩
      simp [hne]
    have hRHS :
        (∑ a : LinearMap.range f,
          if w = (a : W) then (Fintype.card (LinearMap.range f) : ℝ≥0∞)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : w ≠ (a : W) := fun h ↦ hw (h ▸ a.2)
      simp [hne]
    rw [hLHS, hRHS]

/-- The Shannon entropy of the pushforward of the uniform distribution on a finite vector space $V$
under a $K$-linear map $f : V \to_K W$ equals
$\mathrm{finrank}_K(\mathrm{range}(f)) \cdot \log |K|$. -/
theorem pmfShannonEntropyReal_map_linearMap_uniformFintype
    {V W : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] (f : V →ₗ[K] W) :
    pmfShannonEntropyReal ((PMF.uniformFintype V).map f) =
      (Module.finrank K (LinearMap.range f) : ℝ) * Real.log (Fintype.card K : ℝ) := by
  classical
  rw [pmf_map_linearMap_uniformFintype f,
    pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Module.card_eq_pow_finrank (K := K), Nat.cast_pow, Real.log_pow]

namespace LinearPIRQuery

/-- Probability mass function of the unknown message contribution
$Q_j[\mathcal{I}] W_{\mathcal{I}}$ to server $j$'s response when the unknown message symbols
$W_{\mathcal{I}} \in (\mathcal{I} \times \mathrm{Fin}\ L_w \to K)$ are uniformly distributed
(Section 5.3, Eqs. (38)–(41); Section 5.5, Eqs. (74)–(75)). -/
noncomputable def serverUnknownResponsePMF
    (Q : LinearPIRQuery S M Lw ℓ K) (j : Fin S) (I : Finset (Fin M)) :
    PMF (Fin (ℓ j) → K) :=
  (PMF.uniformFintype (SubsetCol I Lw → K)).map (Q.serverSubmatrix j I).mulVecLin

/-- Probability mass function of the unknown message contribution
$Q_{\mathcal{T}}[\mathcal{I}] W_{\mathcal{I}}$ to a server subset $\mathcal{T}$'s responses when
$W_{\mathcal{I}}$ is uniformly distributed
(Section 5.3, Eq. (44); Section 5.5, Eq. `\label{xt}`). -/
noncomputable def subsetUnknownResponsePMF
    (Q : LinearPIRQuery S M Lw ℓ K) (T : Finset (Fin S)) (I : Finset (Fin M)) :
    PMF (SubsetRow ℓ T → K) :=
  (PMF.uniformFintype (SubsetCol I Lw → K)).map (Q.subsetSubmatrix T I).mulVecLin

/-- Probability mass function of the unknown message contribution
$Q_{1:S}[\mathcal{I}] W_{\mathcal{I}}$ to all $S$ servers' responses when $W_{\mathcal{I}}$ is
uniformly distributed (Section 5.3, Eqs. (38)–(41); Section 5.5, Eq. `\label{x1s}`). -/
noncomputable def stackedUnknownResponsePMF
    (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M)) :
    PMF (StackedRow S ℓ → K) :=
  (PMF.uniformFintype (SubsetCol I Lw → K)).map (Q.stackedSubmatrix I).mulVecLin

/-- The Shannon entropy of server $j$'s unknown message contribution
$Q_j[\mathcal{I}] W_{\mathcal{I}}$ equals $\mathrm{rank}(Q_j[\mathcal{I}]) \cdot \log |K|$. -/
theorem pmfShannonEntropyReal_serverUnknownResponse_eq_rank_mul_log
    (Q : LinearPIRQuery S M Lw ℓ K) (j : Fin S) (I : Finset (Fin M)) :
    pmfShannonEntropyReal (Q.serverUnknownResponsePMF j I) =
      ((Q.serverSubmatrix j I).rank : ℝ) * Real.log (Fintype.card K : ℝ) := by
  rw [serverUnknownResponsePMF, pmfShannonEntropyReal_map_linearMap_uniformFintype, Matrix.rank]

/-- The Shannon entropy of server subset $\mathcal{T}$'s unknown message contribution
$Q_{\mathcal{T}}[\mathcal{I}] W_{\mathcal{I}}$ equals
$\mathrm{rank}(Q_{\mathcal{T}}[\mathcal{I}]) \cdot \log |K|$. -/
theorem pmfShannonEntropyReal_subsetUnknownResponse_eq_rank_mul_log
    (Q : LinearPIRQuery S M Lw ℓ K) (T : Finset (Fin S)) (I : Finset (Fin M)) :
    pmfShannonEntropyReal (Q.subsetUnknownResponsePMF T I) =
      ((Q.subsetSubmatrix T I).rank : ℝ) * Real.log (Fintype.card K : ℝ) := by
  rw [subsetUnknownResponsePMF, pmfShannonEntropyReal_map_linearMap_uniformFintype, Matrix.rank]

/-- The Shannon entropy of all $S$ servers' unknown message contribution
$Q_{1:S}[\mathcal{I}] W_{\mathcal{I}}$ equals
$\mathrm{rank}(Q_{1:S}[\mathcal{I}]) \cdot \log |K|$. -/
theorem pmfShannonEntropyReal_stackedUnknownResponse_eq_rank_mul_log
    (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M)) :
    pmfShannonEntropyReal (Q.stackedUnknownResponsePMF I) =
      ((Q.stackedSubmatrix I).rank : ℝ) * Real.log (Fintype.card K : ℝ) := by
  rw [stackedUnknownResponsePMF, pmfShannonEntropyReal_map_linearMap_uniformFintype, Matrix.rank]

/-- **Information-to-Rank Bridge for Server Response Independence (Section 5.3, lines 667–673,
Eq. `\label{lemma4-2}`; Theorem 3, Eq. (44))**:
Over a finite field $K$ with $|K| > 1$, the joint Shannon entropy of the unknown response
vector $Q_{\kappa}[\mathcal{I}] W_{\mathcal{I}}$ across a server subset $\kappa$ equals the sum of
the individual server entropies $\sum_{j \in \kappa} H(Q_j[\mathcal{I}] W_{\mathcal{I}})$ if and
only if
$\mathrm{rank}\ Q_{\kappa}[\mathcal{I}] = \sum_{j \in \kappa} \mathrm{rank}\ Q_j[\mathcal{I}]$. -/
theorem pmfShannonEntropyReal_subsetUnknownResponse_eq_sum_iff_rank_eq
    (hK : 1 < Fintype.card K) (Q : LinearPIRQuery S M Lw ℓ K)
    (κ : Finset (Fin S)) (I : Finset (Fin M)) :
    pmfShannonEntropyReal (Q.subsetUnknownResponsePMF κ I) =
      (∑ j ∈ κ, pmfShannonEntropyReal (Q.serverUnknownResponsePMF j I)) ↔
      (Q.subsetSubmatrix κ I).rank = ∑ j ∈ κ, (Q.serverSubmatrix j I).rank := by
  simp_rw [pmfShannonEntropyReal_subsetUnknownResponse_eq_rank_mul_log,
    pmfShannonEntropyReal_serverUnknownResponse_eq_rank_mul_log, ← Finset.sum_mul]
  have hlog : Real.log (Fintype.card K : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hK))
  rw [mul_eq_mul_right_iff, or_iff_left hlog]
  norm_cast

/-- **Information-to-Rank Bridge for Full Server Set Independence (Section 5.3,
Eq. `\label{lemma4-2}`; Section 5.5, Eq. `\label{theorem2-1}`)**:
Over a finite field $K$ with $|K| > 1$, the joint Shannon entropy of
$Q_{1:S}[\mathcal{I}] W_{\mathcal{I}}$ equals $\sum_{j=1}^S H(Q_j[\mathcal{I}] W_{\mathcal{I}})$
if and only if
$\mathrm{rank}\ Q_{1:S}[\mathcal{I}] = \sum_{j=1}^S \mathrm{rank}\ Q_j[\mathcal{I}]$. -/
theorem pmfShannonEntropyReal_stackedUnknownResponse_eq_sum_iff_rank_eq
    (hK : 1 < Fintype.card K) (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M)) :
    pmfShannonEntropyReal (Q.stackedUnknownResponsePMF I) =
      (∑ j : Fin S, pmfShannonEntropyReal (Q.serverUnknownResponsePMF j I)) ↔
      (Q.stackedSubmatrix I).rank = ∑ j : Fin S, (Q.serverSubmatrix j I).rank := by
  simp_rw [pmfShannonEntropyReal_stackedUnknownResponse_eq_rank_mul_log,
    pmfShannonEntropyReal_serverUnknownResponse_eq_rank_mul_log, ← Finset.sum_mul]
  have hlog : Real.log (Fintype.card K : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hK))
  rw [mul_eq_mul_right_iff, or_iff_left hlog]
  norm_cast

/-- **Information-to-Rank Bridge for Interference Determination (Section 5.3, lines 659–665,
Eq. `\label{enum:m5}`; Section 5.5, lines 918–935, Eq. `\label{pi2}`)**:
Over a finite field $K$ with $|K| > 1$, the interference contribution
$Q_{\mathcal{T}}[\bar{m}] W_{\bar{m}}$ from server subset $\mathcal{T}$ has the same Shannon
entropy as the full interference response $Q_{1:S}[\bar{m}] W_{\bar{m}}$ (corresponding to
$H(\mathcal{X}_{\mathcal{T}}^{(m)} \mid \mathcal{W}_m, \mathcal{Q}_{1:S}^{(m)}) =
H(\mathcal{X}_{1:S}^{(m)} \mid \mathcal{W}_m, \mathcal{Q}_{1:S}^{(m)})$ in Eq. `\label{pi2}`) if
and only if $\mathrm{rank}\ Q_{1:S}[\bar{m}] = \mathrm{rank}\ Q_{\mathcal{T}}[\bar{m}]$. -/
theorem pmfShannonEntropyReal_subsetUnknownResponse_eq_stacked_iff_rank_eq
    (hK : 1 < Fintype.card K)
    (Q : LinearPIRQuery S M Lw ℓ K) (T : Finset (Fin S)) (m : Fin M) :
    pmfShannonEntropyReal (Q.stackedUnknownResponsePMF ({m}ᶜ)) =
      pmfShannonEntropyReal (Q.subsetUnknownResponsePMF T ({m}ᶜ)) ↔
      (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.subsetSubmatrix T ({m}ᶜ)).rank := by
  rw [pmfShannonEntropyReal_stackedUnknownResponse_eq_rank_mul_log,
    pmfShannonEntropyReal_subsetUnknownResponse_eq_rank_mul_log]
  have hlog : Real.log (Fintype.card K : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hK))
  rw [mul_eq_mul_right_iff, or_iff_left hlog]
  norm_cast

end LinearPIRQuery

end ResponseEntropyRankBridge

/-! ## Section 5.3: Conditions for Basic, Robust, and Byzantine Capacity

We formalize the stated matrix-rank conditions in **Lemma 4** and
**Theorem 3 (Conditions for Robust and Byzantine Capacity)**, together with the rate upper-bound
chains Eqs. `\label{rsing}`–`\label{rcap}` and `\label{bsing}`–`\label{bcap}` from the proof of
Theorem 3. -/

section BasicAndAdversarialCapacity

variable {S N M Lw : ℕ} {ℓ : Fin S → ℕ} {ℓN : Fin N → ℕ}
variable {R : Type*} [CommSemiring R]

/-- Equivalence between quantifying over $\bar{\mathcal{I}} \subseteq [1:M] \setminus \{m\}$
(setting $\mathcal{I} = \bar{\mathcal{I}}^c$) and quantifying over subsets
$\mathcal{I} \subseteq [1:M]$ with $m \in \mathcal{I}$. -/
theorem forall_compl_subset_compl_singleton_iff
    {P : Finset (Fin M) → Prop} (m : Fin M) :
    (∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) → P (I_barᶜ)) ↔
      ∀ I : Finset (Fin M), m ∈ I → P I := by
  constructor
  · intro h I hm
    have hsub : Iᶜ ⊆ ({m}ᶜ : Finset (Fin M)) := by
      rw [Finset.compl_subset_compl, Finset.singleton_subset_iff]
      exact hm
    simpa using h (Iᶜ) hsub
  · intro h I_bar hsub
    apply h
    rw [Finset.mem_compl]
    intro hm
    have hmem := hsub hm
    simp at hmem

namespace LinearPIRQuery

/-- **Lemma 4 (Conditions for Capacity Achievability, Section 5.3,
lines 617–623, Eqs. `\label{lemma4-1}`–`\label{lemma4-2}`)**:
The stated matrix-rank conditions on a query realization $Q_{1:S}^{(m)}$ for desired message index
$m \in [1:M]$, with $\bar{m} = [1:M] \setminus \{m\}$ and arbitrary
$\bar{\mathcal{I}} \subseteq \bar{m}$ ($\mathcal{I} = [1:M] \setminus \bar{\mathcal{I}}$):
1. $\mathrm{rank}\ Q_{1:S}^{(m)}[\bar{m}] = \max_{j \in [1:S]}\ \mathrm{rank}\ Q_j^{(m)}[\bar{m}]$
   (Eq. `\label{lemma4-1}`),
2. $\forall \bar{\mathcal{I}} \subseteq \bar{m},\
   \mathrm{rank}\ Q_{1:S}^{(m)}[\mathcal{I}] =
   \sum_{j \in [1:S]} \mathrm{rank}\ Q_j^{(m)}[\mathcal{I}]$
   (Eq. `\label{lemma4-2}`). -/
def SatisfiesBasicCapacityRankCondition
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) : Prop :=
  (Q.stackedSubmatrix ({m}ᶜ)).rank =
      (Finset.univ.sup fun j : Fin S ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) ∧
    ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
      (Q.stackedSubmatrix (I_barᶜ)).rank = ∑ j : Fin S, (Q.serverSubmatrix j (I_barᶜ)).rank

/-- Reformulation of `SatisfiesBasicCapacityRankCondition` quantifying directly over message subsets
$\mathcal{I} \subseteq [1:M]$ containing $m$. -/
theorem satisfiesBasicCapacityRankCondition_iff
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesBasicCapacityRankCondition m ↔
      (Q.stackedSubmatrix ({m}ᶜ)).rank =
          (Finset.univ.sup fun j : Fin S ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) ∧
        ∀ I : Finset (Fin M), m ∈ I →
          (Q.stackedSubmatrix I).rank = ∑ j : Fin S, (Q.serverSubmatrix j I).rank := by
  rw [SatisfiesBasicCapacityRankCondition]
  exact and_congr_right' (forall_compl_subset_compl_singleton_iff
    (P := fun I ↦ (Q.stackedSubmatrix I).rank = ∑ j : Fin S, (Q.serverSubmatrix j I).rank) m)

/-- **Theorem 3 (Conditions for Robust and Byzantine Capacity, Section 5.3, lines 678–689,
Eqs. (43)–(44))**:
The stated matrix-rank conditions on a query realization $Q_{1:S+\mu}^{(m)}$ across $N = S + \mu$
servers ($\mu = U$ for robust PIR, $\mu = 2B$ for Byzantine PIR):
1. $\mathrm{rank}\ Q_{1:S+\mu}^{(m)}[\bar{m}] =
   \max_{j \in [1:S+\mu]}\ \mathrm{rank}\ Q_j^{(m)}[\bar{m}]$ (Eq. (43)),
2. $\forall \kappa \subseteq [1:S+\mu],\ |\kappa| = S \implies
   \forall \bar{\mathcal{I}} \subseteq [1:M] \setminus \{m\},\
   \mathrm{rank}\ Q_{\kappa}^{(m)}[\mathcal{I}] =
   \sum_{j \in \kappa} \mathrm{rank}\ Q_j^{(m)}[\mathcal{I}]$
   (Eq. (44), where $\mathcal{I} = \bar{\mathcal{I}}^c$). -/
def SatisfiesAdversarialCapacityRankCondition
    (S : ℕ) (Q : LinearPIRQuery N M Lw ℓN R) (m : Fin M) : Prop :=
  (Q.stackedSubmatrix ({m}ᶜ)).rank =
      (Finset.univ.sup fun j : Fin N ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) ∧
    ∀ κ : Finset (Fin N), κ.card = S →
      ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
        (Q.subsetSubmatrix κ (I_barᶜ)).rank = ∑ j ∈ κ, (Q.serverSubmatrix j (I_barᶜ)).rank

/-- **Robust PIR specialization of Theorem 3 (Section 5.3, lines 703–711, Eqs. (48)–(49))**:
$\mu = U$ unresponsive servers among $S + U$ total servers. -/
abbrev SatisfiesRobustCapacityRankCondition
    {S U : ℕ} {ℓU : Fin (S + U) → ℕ}
    (Q : LinearPIRQuery (S + U) M Lw ℓU R) (m : Fin M) : Prop :=
  Q.SatisfiesAdversarialCapacityRankCondition S m

/-- **Byzantine PIR specialization of Theorem 3 (Section 5.3, lines 724–732, Eqs. (53)–(54))**:
$\mu = 2B$ redundant servers for $B$ Byzantine servers among $S + 2B$ total servers. -/
abbrev SatisfiesByzantineCapacityRankCondition
    {S B : ℕ} {ℓB : Fin (S + 2 * B) → ℕ}
    (Q : LinearPIRQuery (S + 2 * B) M Lw ℓB R) (m : Fin M) : Prop :=
  Q.SatisfiesAdversarialCapacityRankCondition S m

/-- Row index equivalence between `SubsetRow ℓ Finset.univ` and `StackedRow S ℓ`. -/
def univRowEquiv (ℓ : Fin S → ℕ) :
    SubsetRow ℓ (Finset.univ : Finset (Fin S)) ≃ StackedRow S ℓ where
  toFun jr := ⟨jr.1.1, jr.2⟩
  invFun jr := ⟨⟨jr.1, Finset.mem_univ jr.1⟩, jr.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- When $N = S$ ($\mu = 0$ adversarial servers), the adversarial capacity rank condition of
Theorem 3 coincides with the basic capacity rank condition of Lemma 4. -/
theorem satisfiesAdversarialCapacityRankCondition_self_iff
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesAdversarialCapacityRankCondition S m ↔ Q.SatisfiesBasicCapacityRankCondition m := by
  refine and_congr_right' ⟨fun h I_bar hI ↦ ?_, fun h κ hκ I_bar hI ↦ ?_⟩
  · have hcard : (Finset.univ : Finset (Fin S)).card = S :=
      Finset.card_univ.trans (Fintype.card_fin S)
    have hsub := h Finset.univ hcard I_bar hI
    have hmat : Q.subsetSubmatrix Finset.univ (I_barᶜ) =
        (Q.stackedSubmatrix (I_barᶜ)).submatrix (univRowEquiv ℓ) (Equiv.refl _) := rfl
    rw [hmat, Matrix.rank_submatrix] at hsub
    exact hsub
  · have hκ_univ : κ = Finset.univ :=
      Finset.eq_univ_of_card κ (hκ.trans (Fintype.card_fin S).symm)
    subst hκ_univ
    have hmat : Q.subsetSubmatrix Finset.univ (I_barᶜ) =
        (Q.stackedSubmatrix (I_barᶜ)).submatrix (univRowEquiv ℓ) (Equiv.refl _) := rfl
    rw [hmat, Matrix.rank_submatrix]
    exact h I_bar hI

end LinearPIRQuery

/-- **Proof of Theorem 3 — Robust PIR Rate Upper-Bound Chain (Section 5.3, lines 691–702,
Eqs. `\label{rsing}`–`\label{rcap}`)**:
If all server conditional response entropies
$H_j = H(\mathcal{X}_j^{(m)} \mid \mathcal{Q}_{1:N}^{(m)})$ are non-negative and an $S$-server
subset $\kappa \subseteq [1:N]$ ($N = S + U$) has positive entropy sum $\sum_{j \in \kappa} H_j > 0$
satisfying the basic PIR capacity bound
$L_w / \sum_{j \in \kappa} H_j \le \mathcal{C}_{\mathrm{Rob}}(S, M)$, then the download rate
$\mathcal{R} = L_w / \sum_{j=1}^N H_j$ satisfies
$$\mathcal{R} \le \frac{L_w}{\sum_{j \in \kappa} H_j} \le \mathcal{C}_{\mathrm{Rob}}(S, M).$$ -/
theorem robustRate_le_of_subset_sum_le
    {N S M Lw : ℕ} {H : Fin N → ℝ} {κ : Finset (Fin N)}
    (hH_nonneg : ∀ j, 0 ≤ H j) (hκ_pos : 0 < ∑ j ∈ κ, H j)
    (hcap : (Lw : ℝ) / (∑ j ∈ κ, H j) ≤ robustCapacity S M) :
    downloadRate (Lw : ℝ) H ≤ (Lw : ℝ) / (∑ j ∈ κ, H j) ∧
      downloadRate (Lw : ℝ) H ≤ robustCapacity S M := by
  have hsum_le : ∑ j ∈ κ, H j ≤ ∑ j : Fin N, H j :=
    Finset.sum_le_univ_sum_of_nonneg hH_nonneg
  have hstep1 : downloadRate (Lw : ℝ) H ≤ (Lw : ℝ) / (∑ j ∈ κ, H j) := by
    rw [downloadRate_def]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg Lw) hκ_pos hsum_le
  exact ⟨hstep1, hstep1.trans hcap⟩

/-- **Proof of Theorem 3 — Byzantine PIR Rate Upper-Bound Chain (Section 5.3, lines 713–723,
Eqs. `\label{bsing}`–`\label{bcap}`)**:
When each of the $S + 2B$ servers has conditional response entropy $H_0 > 0$ (achieved under
symmetric MDS error-correcting encoding across the $S + 2B$ servers) and any $S$-server subset
$\kappa$ satisfies the basic PIR capacity bound
$L_w / (S \cdot H_0) \le \mathcal{C}_{\mathrm{Rob}}(S, M)$, the download rate
$\mathcal{R} = L_w / \sum_{j=1}^{S+2B} H_0$ satisfies
$$\mathcal{R} = \frac{S}{S + 2B} \cdot \frac{L_w}{S \cdot H_0} \le
  \frac{S}{S + 2B} \cdot \frac{1 - 1/S}{1 - (1/S)^M} = \mathcal{C}_{\mathrm{Byz}}(S, B, M).$$ -/
theorem byzantineRate_le_of_uniform_server_entropy
    {S M B Lw : ℕ} {H₀ : ℝ} (hS : 0 < S)
    (hcap : downloadRate (Lw : ℝ) (fun _ : Fin S ↦ H₀) ≤ robustCapacity S M) :
    downloadRate (Lw : ℝ) (fun _ : Fin (S + 2 * B) ↦ H₀) =
        ((S : ℝ) / ((S : ℝ) + 2 * (B : ℝ))) * downloadRate (Lw : ℝ) (fun _ : Fin S ↦ H₀) ∧
      downloadRate (Lw : ℝ) (fun _ : Fin (S + 2 * B) ↦ H₀) ≤ byzantineCapacity S B M := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hcast : ((S + 2 * B : ℕ) : ℝ) = (S : ℝ) + 2 * (B : ℝ) := by push_cast; ring
  have hEq : downloadRate (Lw : ℝ) (fun _ : Fin (S + 2 * B) ↦ H₀) =
      ((S : ℝ) / ((S : ℝ) + 2 * (B : ℝ))) * downloadRate (Lw : ℝ) (fun _ : Fin S ↦ H₀) := by
    rw [downloadRate_def, downloadRate_def, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hcast,
      div_mul_div_comm, mul_comm ((S : ℝ) + 2 * (B : ℝ)) ((S : ℝ) * H₀),
      mul_assoc (S : ℝ) H₀, mul_div_mul_left _ _ hS_ne, mul_comm H₀]
  refine ⟨hEq, ?_⟩
  rw [hEq, byzantineCapacity_def]
  have hfactor_nonneg : 0 ≤ (S : ℝ) / ((S : ℝ) + 2 * (B : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_left hcap hfactor_nonneg

end BasicAndAdversarialCapacity

/-! ## Section 5.5: Conditions for Colluding Capacity (Theorem 5)

We formalize **Theorem 5 (Conditions for Capacity Achievability, lines 859–866,
Eqs. `\label{theorem2-1}`–`\label{theorem2-2}`)**, its non-colluding specialization at $T = 1$
(cf. lines 279, 293, 440), and the uniform all-$\mathcal{T}$ interference rank condition derived in
Eq. `\label{pi2}` and line 928 of the proof. -/

namespace LinearPIRQuery

section ColludingCapacity

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {R : Type*} [CommSemiring R]

/-- **Theorem 5 (Conditions for Capacity Achievability of Colluding PIR, Section 5.5,
lines 859–866, Eqs. `\label{theorem2-1}`–`\label{theorem2-2}`)**:
The stated matrix-rank conditions on a query realization $Q_{1:S}^{(m)}$ for desired message index
$m \in [1:M]$ and collusion threshold $T$:
1. $\forall \bar{\mathcal{I}} \subseteq [1:M] \setminus \{m\},\
   \mathrm{rank}\ Q_{1:S}^{(m)}[\mathcal{I}] = \sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\mathcal{I}]$
   (Eq. `\label{theorem2-1}`, where $\mathcal{I} = \bar{\mathcal{I}}^c$),
2. $\mathrm{rank}\ Q_{1:S}^{(m)}[\bar{m}] =
   \max_{\mathcal{T} \subseteq [1:S], |\mathcal{T}| = T}\
   \mathrm{rank}\ Q_{\mathcal{T}}^{(m)}[\bar{m}]$
   (Eq. `\label{theorem2-2}`). -/
def SatisfiesColludingCapacityRankCondition
    (T : ℕ) (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) : Prop :=
  (∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
      (Q.stackedSubmatrix (I_barᶜ)).rank = ∑ j : Fin S, (Q.serverSubmatrix j (I_barᶜ)).rank) ∧
    (Q.stackedSubmatrix ({m}ᶜ)).rank =
      ((Finset.univ.filter fun T_set : Finset (Fin S) ↦ T_set.card = T).sup
        fun T_set ↦ (Q.subsetSubmatrix T_set ({m}ᶜ)).rank)

/-- **Uniform Colluding Interference Rank Condition (Section 5.5, Proof of Theorem 5,
Eq. `\label{pi2}` & line 928)**:
In the proof of Theorem 5, Eq. `\label{dep}` / `\label{pi2}` states that
$H(\mathcal{X}_{\mathcal{T}}^{(m)} \mid \mathcal{W}_m, \mathcal{Q}_{1:S}^{(m)}) =
H(\mathcal{X}_{1:S}^{(m)} \mid \mathcal{W}_m, \mathcal{Q}_{1:S}^{(m)})$ for **every** colluding
subset $\mathcal{T} \subseteq [1:S]$ with $|\mathcal{T}| = T$ ("$Q_{1:S}^{(m)}[\bar{m}]$ must be
determined by $Q_{\mathcal{T}}^{(m)}[\bar{m}]$ for any $\mathcal{T}$", line 928), which translates
via the entropy-rank bridge to
$\forall \mathcal{T} \subseteq [1:S], |\mathcal{T}| = T \implies
\mathrm{rank}\ Q_{1:S}^{(m)}[\bar{m}] = \mathrm{rank}\ Q_{\mathcal{T}}^{(m)}[\bar{m}]$. -/
def SatisfiesUniformColludingInterferenceRankCondition
    (T : ℕ) (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) : Prop :=
  ∀ T_set : Finset (Fin S), T_set.card = T →
    (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.subsetSubmatrix T_set ({m}ᶜ)).rank

/-- When $T \le S$, the uniform all-$\mathcal{T}$ interference rank condition from Eq. `\label{pi2}`
implies the stated `max` condition Eq. `\label{theorem2-2}` of Theorem 5. -/
theorem rank_stackedSubmatrix_eq_sup_of_uniformColludingInterferenceRankCondition
    {T : ℕ} (hTS : T ≤ S) {Q : LinearPIRQuery S M Lw ℓ R} {m : Fin M}
    (hunif : Q.SatisfiesUniformColludingInterferenceRankCondition T m) :
    (Q.stackedSubmatrix ({m}ᶜ)).rank =
      ((Finset.univ.filter fun T_set : Finset (Fin S) ↦ T_set.card = T).sup
        fun T_set ↦ (Q.subsetSubmatrix T_set ({m}ᶜ)).rank) := by
  have hex : ∃ T₀ : Finset (Fin S), T₀.card = T := by
    obtain ⟨T₀, _, hcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin S)))
        (by simpa using hTS)
    exact ⟨T₀, hcard⟩
  rcases hex with ⟨T₀, hT₀⟩
  apply le_antisymm
  · rw [hunif T₀ hT₀]
    refine Finset.le_sup
      (f := fun T_set : Finset (Fin S) ↦ (Q.subsetSubmatrix T_set ({m}ᶜ)).rank) ?_
    simp [hT₀]
  · refine Finset.sup_le fun T_set hT_set ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT_set
    exact (hunif T_set hT_set).ge

/-- Row index equivalence between `SubsetRow ℓ {j}` and `Fin (ℓ j)`. -/
def singletonRowEquiv (ℓ : Fin S → ℕ) (j : Fin S) :
    SubsetRow ℓ ({j} : Finset (Fin S)) ≃ Fin (ℓ j) where
  toFun jr := Fin.cast (by rw [Finset.mem_singleton.mp jr.1.2]) jr.2
  invFun r := ⟨⟨j, Finset.mem_singleton_self j⟩, r⟩
  left_inv := by
    rintro ⟨⟨j', hj'⟩, r⟩
    have hj : j' = j := Finset.mem_singleton.mp hj'
    subst hj
    rfl
  right_inv _ := rfl

/-- For a singleton server subset $\{j\}$, the rank of $Q_{\{j\}}[\mathcal{I}]$ equals the rank of
the single-server query matrix $Q_j[\mathcal{I}]$. -/
theorem rank_subsetSubmatrix_singleton
    (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) (I : Finset (Fin M)) :
    (Q.subsetSubmatrix ({j} : Finset (Fin S)) I).rank = (Q.serverSubmatrix j I).rank := by
  have hmat : Q.subsetSubmatrix ({j} : Finset (Fin S)) I =
      (Q.serverSubmatrix j I).submatrix (singletonRowEquiv ℓ j) (Equiv.refl _) := by
    ext ⟨⟨j', hj'⟩, r⟩ kc
    have hj : j' = j := Finset.mem_singleton.mp hj'
    subst hj
    rfl
  rw [hmat, Matrix.rank_submatrix]

/-- **Equivalence of Theorem 5 at $T = 1$ with Lemma 4 (cf. lines 279, 293, 440)**:
When $|\mathcal{T}| = 1$, the colluding capacity rank conditions of Theorem 5 coincide with the
basic PIR capacity rank conditions of Lemma 4. -/
theorem satisfiesColludingCapacityRankCondition_one_iff
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesColludingCapacityRankCondition 1 m ↔ Q.SatisfiesBasicCapacityRankCondition m := by
  rw [SatisfiesColludingCapacityRankCondition, SatisfiesBasicCapacityRankCondition, and_comm]
  refine and_congr_left' (eq_iff_eq_cancel_left.mpr ?_)
  apply le_antisymm
  · refine Finset.sup_le fun T_set hT_set ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hT_set
    rcases hT_set with ⟨j, rfl⟩
    rw [Q.rank_subsetSubmatrix_singleton j ({m}ᶜ)]
    exact Finset.le_sup (f := fun j : Fin S ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank)
      (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ ↦ ?_
    rw [← Q.rank_subsetSubmatrix_singleton j ({m}ᶜ)]
    refine Finset.le_sup
      (f := fun T_set : Finset (Fin S) ↦ (Q.subsetSubmatrix T_set ({m}ᶜ)).rank) ?_
    simp

end ColludingCapacity

end LinearPIRQuery

/-! ## Section 5.6: Summary Tables 1 and 2 (`\label{robustterms}` and `\label{colludingterms}`)

We formalize the complete condition bundles of **Table 1 (Conditions for Robust and Byzantine PIR)**
and **Table 2 (Conditions for Colluding PIR)** for homogeneous row dimensions
$\ell_j \equiv L_q$. -/

section SummaryTables

variable {M S N Lq Lw : ℕ} {F R : Type*}

/-- The query constructor $\psi_Q : \mathrm{Fin}\ M \times F \to (\mathrm{Fin}\ N \to
(\mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ L_q)\ (\mathrm{Fin}\ L_w)\ R))$ associated to a
family of linear PIR query schemes $Q : \mathrm{Fin}\ M \to F \to
\mathrm{LinearPIRQuery}\ N\ M\ L_w\ (\mathrm{fun}\ \_ \mapsto L_q)\ R$. -/
def linearQueryConstructor
    (Q : Fin M → F → LinearPIRQuery N M Lw (fun _ ↦ Lq) R) :
    Fin M × F → (Fin N → (Fin M → Matrix (Fin Lq) (Fin Lw) R)) :=
  fun mf j k ↦ (Q mf.1 mf.2).block j k

@[simp]
theorem linearQueryConstructor_apply
    (Q : Fin M → F → LinearPIRQuery N M Lw (fun _ ↦ Lq) R)
    (mf : Fin M × F) (j : Fin N) (k : Fin M) :
    linearQueryConstructor Q mf j k = (Q mf.1 mf.2).block j k := rfl

variable [Fintype F] [CommSemiring R] [DecidableEq (Matrix (Fin Lq) (Fin Lw) R)]

/-- **Table 1 (Conditions for Robust and Byzantine PIR, Section 5.6,
lines 943–969)**:
A family of linear PIR queries $Q^{(m, f)}$ across $N = S + \mu$ servers ($\mu = U$ for robust PIR,
$\mu = 2B$ for Byzantine PIR) satisfies the literal Table 1 conditions if:
1. **Correctness**: for every desired index $m \in [1:M]$ and random factor $f \in F$,
   $Q^{(m, f)}$ satisfies the Theorem 1 matrix correctness condition (note that for $\mu > 0$,
   Section 5.3 and `CapacityConverse.lean` require $S$-subset correctness via `restrictServers`),
2. **Privacy**: for every server $j \in [1:S+\mu]$, desired indices $m, m' \in [1:M]$, and single
   query realization $q_j$, $|\{F \mid \mathcal{Q}_j^{(m)} = q_j\}| =
   |\{F \mid \mathcal{Q}_j^{(m')} = q_j\}|$,
3. **Capacity**: for every desired index $m \in [1:M]$ and random factor $f \in F$, $Q^{(m, f)}$
   satisfies `(Q m f).SatisfiesAdversarialCapacityRankCondition S m`. -/
def SatisfiesTable1Conditions
    (S : ℕ) (Q : Fin M → F → LinearPIRQuery N M Lw (fun _ ↦ Lq) R) : Prop :=
  (∀ (m : Fin M) (f : F), (Q m f).SatisfiesCorrectnessCondition m) ∧
    (∀ (j : Fin N) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) R),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
    (∀ (m : Fin M) (f : F), (Q m f).SatisfiesAdversarialCapacityRankCondition S m)

/-- **Table 2 (Conditions for Colluding PIR, Section 5.6,
lines 970–995)**:
A family of linear PIR queries $Q^{(m, f)}$ across $S$ servers with collusion threshold $T$
satisfies the Table 2 conditions if:
1. **Correctness**: for every $m \in [1:M]$ and $f \in F$, $\exists D_m$ satisfying Eq. (3)
   (`SatisfiesCorrectnessCondition`),
2. **Privacy**: for every colluding server subset $\mathcal{T} \subseteq [1:S]$ with
   $|\mathcal{T}| = T$, desired indices $m, m' \in [1:M]$, and query realization $q_{\mathcal{T}}$,
   $|\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| =
   |\{F \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}|$,
3. **Capacity**: for every $m \in [1:M]$ and $f \in F$, $Q^{(m, f)}$ satisfies
   `(Q m f).SatisfiesColludingCapacityRankCondition T m`. -/
def SatisfiesTable2Conditions
    (T : ℕ) (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) R) : Prop :=
  (∀ (m : Fin M) (f : F), (Q m f).SatisfiesCorrectnessCondition m) ∧
    (∀ (T_set : Finset (Fin S)), T_set.card = T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) R)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card) ∧
    (∀ (m : Fin M) (f : F), (Q m f).SatisfiesColludingCapacityRankCondition T m)

end SummaryTables

/-! ## Expected Download Rank Bridge and Server Subset Restriction -/

section ExpectedDownloadRankAndRestrict

/-- Expected download rank $\frac{1}{|F|} \sum_{f \in F} \mathrm{rank}\ Q_j^{(m, f)}$ of server
$j$'s response for desired message $m \in [1:M]$ under uniform random factor $f \in F$. -/
noncomputable def expectedServerDownloadRank {S M Lw Lq : ℕ} {F K : Type*}
    [Fintype F] [CommSemiring K]
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (j : Fin S) : ℝ :=
  (∑ f : F, (((Q m f).serverSubmatrix j Finset.univ).rank : ℝ)) / (Fintype.card F : ℝ)

theorem expectedServerDownloadRank_def {S M Lw Lq : ℕ} {F K : Type*}
    [Fintype F] [CommSemiring K]
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (j : Fin S) :
    expectedServerDownloadRank Q m j =
      (∑ f : F, (((Q m f).serverSubmatrix j Finset.univ).rank : ℝ)) / (Fintype.card F : ℝ) := rfl

theorem expectedServerDownloadRank_nonneg {S M Lw Lq : ℕ} {F K : Type*}
    [Fintype F] [CommSemiring K]
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (j : Fin S) :
    0 ≤ expectedServerDownloadRank Q m j := by unfold expectedServerDownloadRank; positivity

/-- **Expected Server Download Rank vs. Conditional Response Entropy Bridge**. -/
theorem downloadRate_expectedServerDownloadRank_eq_condEntropy {S M Lw Lq : ℕ} {F K : Type*}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Field K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (hK : 1 < Fintype.card K) (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) :
    let μFW : MeasureTheory.Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    downloadRate (Lw : ℝ) (expectedServerDownloadRank Q m) =
      downloadRate (shannonEntropyRVReal (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.2 m) μFW)
        (fun j : Fin S ↦ condEntropyRVReal
          (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q m ω.1).serverResponse j ω.2)
          (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.1) μFW) := by
  classical
  intro μFW
  have hlog_ne : Real.log (Fintype.card K : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hK))
  have hmap : μFW.map (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.2 m) =
      (PMF.uniformFintype (Fin Lw → K)).toMeasure := by
    have hmeas : Measurable (fun W : Fin M → Fin Lw → K ↦ W m) := measurable_pi_apply m
    change μFW.map ((fun W : Fin M → Fin Lw → K ↦ W m) ∘ Prod.snd) = _
    rw [← MeasureTheory.Measure.map_map hmeas measurable_snd,
      show μFW.map Prod.snd = μFW.snd from rfl, MeasureTheory.Measure.snd_prod,
      PMF.toMeasure_map _ _ hmeas]
    congr 1; ext w; rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
    let e : (Fin M → Fin Lw → K) ≃ (Fin Lw → K) × ({j : Fin M // j ≠ m} → Fin Lw → K) :=
      { toFun := fun W ↦ (W m, fun j ↦ W j.1)
        invFun := fun p k ↦ if hk : k = m then p.1 else p.2 ⟨k, hk⟩
        left_inv := fun W ↦ funext fun k ↦ by by_cases hk : k = m <;> simp [hk]
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨_, hj⟩ ↦ by simp [hj]) }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have he : ∀ w' r, e.symm (w', r) m = w' := fun w' r ↦ by simp [e]
    simp_rw [PMF.uniformFintype_apply, he]
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show Fintype.card (Fin M → Fin Lw → K) = Fintype.card (Fin Lw → K) *
            Fintype.card ({j : Fin M // j ≠ m} → Fin Lw → K) by
          rw [Fintype.card_congr e, Fintype.card_prod],
        Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
        mul_comm (Fintype.card (Fin Lw → K) : ℝ≥0∞)⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    · intro w' _ hw'; simp [hw'.symm]
    · intro hw; exact (hw (Finset.mem_univ w)).elim
  have hHmsg : shannonEntropyRVReal (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.2 m) μFW =
      (Lw : ℝ) * Real.log (Fintype.card K : ℝ) := by
    rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hHresp (j : Fin S) : condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q m ω.1).serverResponse j ω.2)
      (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.1) μFW =
      expectedServerDownloadRank Q m j * Real.log (Fintype.card K : ℝ) := by
    rw [condEntropyRVReal_serverResponse_eq_expected_rank (Q m) j]
    congr 2; exact Finset.sum_congr rfl fun f _ ↦ by rw [(Q m f).rank_serverSubmatrix_univ j]
  rw [downloadRate_def, downloadRate_def, hHmsg]; simp_rw [hHresp, ← Finset.sum_mul]
  exact (mul_div_mul_right (Lw : ℝ) (∑ j : Fin S, expectedServerDownloadRank Q m j) hlog_ne).symm

namespace LinearPIRQuery

/-- Restricts an $N$-server linear PIR query $Q$ to an $S$-server subset
$\kappa \subseteq [1:N]$. -/
def restrictServers {N S M Lw Lq : ℕ} {R : Type*}
    (Q : LinearPIRQuery N M Lw (fun _ ↦ Lq) R) {κ : Finset (Fin N)} (e : Fin S ≃ κ) :
    LinearPIRQuery S M Lw (fun _ ↦ Lq) R where
  block j k := Q.block (e j).1 k

@[simp]
theorem restrictServers_block {N S M Lw Lq : ℕ} {R : Type*}
    (Q : LinearPIRQuery N M Lw (fun _ ↦ Lq) R) {κ : Finset (Fin N)} (e : Fin S ≃ κ)
    (j : Fin S) (k : Fin M) : (Q.restrictServers e).block j k = Q.block (e j).1 k := rfl

end LinearPIRQuery

end ExpectedDownloadRankAndRestrict

/-! ## Repaired Rank Conditions for Basic, Robust, Byzantine, and Colluding PIR -/

namespace LinearPIRQuery

section RepairedRankConditions

variable {S N M Lw : ℕ} {ℓ : Fin S → ℕ} {ℓN : Fin N → ℕ} {R : Type*} [CommSemiring R]

private lemma rank_stacked_eq_sup_of_forall_eq [StrongRankCondition R]
    (Q : LinearPIRQuery N M Lw ℓN R) (m : Fin M)
    (h : ∀ j : Fin N, (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.serverSubmatrix j ({m}ᶜ)).rank) :
    (Q.stackedSubmatrix ({m}ᶜ)).rank =
      (Finset.univ.sup fun j : Fin N ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) := by
  by_cases hN : N = 0
  · subst hN; have := (Q.stackedSubmatrix ({m}ᶜ)).rank_le_card_height
    have : Fintype.card (StackedRow 0 ℓN) = 0 := Fintype.card_eq_zero
    rw [show (Q.stackedSubmatrix ({m}ᶜ)).rank = 0 by omega, Finset.univ_eq_empty, Finset.sup_empty]
    rfl
  · let j₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    exact le_antisymm (h j₀ ▸ Finset.le_sup
        (f := fun j : Fin N ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) (Finset.mem_univ j₀))
      (Q.sup_rank_serverSubmatrix_le_rank_stackedSubmatrix ({m}ᶜ))

/-- **Repaired Theorem 5 Colluding Capacity Rank Condition**. -/
def SatisfiesRepairedColludingCapacityRankCondition
    (T : ℕ) (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) : Prop :=
  (∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
      (Q.stackedSubmatrix (I_barᶜ)).rank = ∑ j : Fin S, (Q.serverSubmatrix j (I_barᶜ)).rank) ∧
    Q.SatisfiesUniformColludingInterferenceRankCondition T m

theorem SatisfiesRepairedColludingCapacityRankCondition.to_literal
    {T : ℕ} {Q : LinearPIRQuery S M Lw ℓ R} {m : Fin M}
    (h : Q.SatisfiesRepairedColludingCapacityRankCondition T m) (hTS : T ≤ S) :
    Q.SatisfiesColludingCapacityRankCondition T m :=
  ⟨h.1, rank_stackedSubmatrix_eq_sup_of_uniformColludingInterferenceRankCondition hTS h.2⟩

/-- **Repaired Lemma 4 Basic Capacity Rank Condition**. -/
def SatisfiesRepairedBasicCapacityRankCondition
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) : Prop :=
  (∀ j : Fin S, (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.serverSubmatrix j ({m}ᶜ)).rank) ∧
    ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
      (Q.stackedSubmatrix (I_barᶜ)).rank = ∑ j : Fin S, (Q.serverSubmatrix j (I_barᶜ)).rank

theorem satisfiesRepairedBasicCapacityRankCondition_iff
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesRepairedBasicCapacityRankCondition m ↔
      (∀ j : Fin S, (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.serverSubmatrix j ({m}ᶜ)).rank) ∧
        ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
          (Q.stackedSubmatrix (I_barᶜ)).rank = ∑ j : Fin S, (Q.serverSubmatrix j (I_barᶜ)).rank :=
  Iff.rfl

theorem satisfiesRepairedColludingCapacityRankCondition_one_iff
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesRepairedColludingCapacityRankCondition 1 m ↔
      Q.SatisfiesRepairedBasicCapacityRankCondition m := by
  rw [SatisfiesRepairedColludingCapacityRankCondition, SatisfiesRepairedBasicCapacityRankCondition,
    and_comm]
  refine and_congr_left' ⟨fun h j ↦ ?_, fun h T_set hT ↦ ?_⟩
  · simpa [Q.rank_subsetSubmatrix_singleton j ({m}ᶜ)] using h {j} (Finset.card_singleton j)
  · rcases Finset.card_eq_one.mp hT with ⟨j, rfl⟩
    rw [Q.rank_subsetSubmatrix_singleton j ({m}ᶜ)]; exact h j

theorem SatisfiesRepairedBasicCapacityRankCondition.to_literal [StrongRankCondition R]
    {Q : LinearPIRQuery S M Lw ℓ R} {m : Fin M}
      (h : Q.SatisfiesRepairedBasicCapacityRankCondition m) :
    Q.SatisfiesBasicCapacityRankCondition m := ⟨rank_stacked_eq_sup_of_forall_eq Q m h.1, h.2⟩

/-- **Repaired Theorem 3 Adversarial Capacity Rank Condition**. -/
def SatisfiesRepairedAdversarialCapacityRankCondition
    (S : ℕ) (Q : LinearPIRQuery N M Lw ℓN R) (m : Fin M) : Prop :=
  (∀ j : Fin N, (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.serverSubmatrix j ({m}ᶜ)).rank) ∧
    ∀ κ : Finset (Fin N), κ.card = S →
      ∀ I_bar : Finset (Fin M), I_bar ⊆ ({m}ᶜ : Finset (Fin M)) →
        (Q.subsetSubmatrix κ (I_barᶜ)).rank = ∑ j ∈ κ, (Q.serverSubmatrix j (I_barᶜ)).rank

/-- **Repaired Robust PIR Capacity Rank Condition** ($\mu = U$). -/
abbrev SatisfiesRepairedRobustCapacityRankCondition {S U : ℕ} {ℓU : Fin (S + U) → ℕ}
    (Q : LinearPIRQuery (S + U) M Lw ℓU R) (m : Fin M) : Prop :=
  Q.SatisfiesRepairedAdversarialCapacityRankCondition S m

/-- **Repaired Byzantine PIR Capacity Rank Condition** ($\mu = 2B$). -/
abbrev SatisfiesRepairedByzantineCapacityRankCondition {S B : ℕ} {ℓB : Fin (S + 2 * B) → ℕ}
    (Q : LinearPIRQuery (S + 2 * B) M Lw ℓB R) (m : Fin M) : Prop :=
  Q.SatisfiesRepairedAdversarialCapacityRankCondition S m

theorem SatisfiesRepairedAdversarialCapacityRankCondition.to_literal [StrongRankCondition R]
    {S : ℕ} {Q : LinearPIRQuery N M Lw ℓN R} {m : Fin M}
    (h : Q.SatisfiesRepairedAdversarialCapacityRankCondition S m) :
    Q.SatisfiesAdversarialCapacityRankCondition S m :=
  ⟨rank_stacked_eq_sup_of_forall_eq Q m h.1, h.2⟩

theorem SatisfiesRepairedRobustCapacityRankCondition.to_literal [StrongRankCondition R]
    {S U : ℕ} {ℓU : Fin (S + U) → ℕ} {Q : LinearPIRQuery (S + U) M Lw ℓU R} {m : Fin M}
    (h : Q.SatisfiesRepairedRobustCapacityRankCondition m) :
    Q.SatisfiesRobustCapacityRankCondition m :=
  SatisfiesRepairedAdversarialCapacityRankCondition.to_literal h

theorem SatisfiesRepairedByzantineCapacityRankCondition.to_literal [StrongRankCondition R]
    {S B : ℕ} {ℓB : Fin (S + 2 * B) → ℕ} {Q : LinearPIRQuery (S + 2 * B) M Lw ℓB R} {m : Fin M}
    (h : Q.SatisfiesRepairedByzantineCapacityRankCondition m) :
    Q.SatisfiesByzantineCapacityRankCondition m :=
  SatisfiesRepairedAdversarialCapacityRankCondition.to_literal h

theorem satisfiesRepairedAdversarialCapacityRankCondition_self_iff
    (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesRepairedAdversarialCapacityRankCondition S m ↔
      Q.SatisfiesRepairedBasicCapacityRankCondition m := by
  have hmat : ∀ I_bar : Finset (Fin M), Q.subsetSubmatrix Finset.univ (I_barᶜ) =
      (Q.stackedSubmatrix (I_barᶜ)).submatrix (univRowEquiv ℓ) (Equiv.refl _) := fun _ ↦ rfl
  refine and_congr_right' ⟨fun h I_bar hI ↦ ?_, fun h κ hκ I_bar hI ↦ ?_⟩
  · have hsub := h Finset.univ (Finset.card_univ.trans (Fintype.card_fin S)) I_bar hI
    rwa [hmat, Matrix.rank_submatrix] at hsub
  · obtain rfl : κ = Finset.univ :=
      Finset.eq_univ_of_card κ (hκ.trans (Fintype.card_fin S).symm)
    rw [hmat, Matrix.rank_submatrix]; exact h I_bar hI

end RepairedRankConditions

end LinearPIRQuery


end Papers.arxiv_2511_06003
