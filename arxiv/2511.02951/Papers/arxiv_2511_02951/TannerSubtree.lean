module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheida Rabeti, Hessam Mahdavifar, "List
   Decoding and New Bicycle Code Constructions for Quantum LDPC Codes", arXiv:2511.02951 (v1),
   https://arxiv.org/abs/2511.02951v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Hamming

/-!
# Tanner Graphs, Belief Propagation, Redundant Subtree Layering, and MBBP-LD Decoding

Formalizes Section II.B (Belief Propagation Decoding), Section III (Multiple-Bases
Belief-Propagation List-Decoding via Tree-Based Construction, Algorithm 1, Algorithm 2, Lemma 2,
Remarks 1–2, and Frequency-Weighted Scoring), and Section V.B (Complexity Analysis of MBBP-LD) of
Rabeti and Mahdavifar, *List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes*
(`arXiv:2511.02951v1`).

## Main declarations

- **Tanner graphs and belief propagation message passing** (Section II.B, Eqs. (2)–(3)):
  - `Papers.arxiv_2511_02951.checkNeighbors`, `Papers.arxiv_2511_02951.varNeighbors`,
    `Papers.arxiv_2511_02951.tannerGraph`, `Papers.arxiv_2511_02951.IsCheckRegular`:
    Tanner graph neighborhood sets, bipartite `SimpleGraph (Vc ⊕ Vv)` representation, edge count
    identity `sum_card_checkNeighbors_eq_sum_card_varNeighbors` (Remark 1), and check-regularity.
  - `Papers.arxiv_2511_02951.channelLLR`, `Papers.arxiv_2511_02951.atanhReal`,
    `Papers.arxiv_2511_02951.bpCheckToVar`, `Papers.arxiv_2511_02951.bpVarToCheck`,
    `Papers.arxiv_2511_02951.bpPosteriorLLR`, `Papers.arxiv_2511_02951.bpHardDecision`,
    `Papers.arxiv_2511_02951.SatisfiesSyndrome`: BP message-passing equations and hard-decision
    syndrome convergence criterion.
- **Redundant parity-check matrix extension and code invariance** (Section III.A, Eq. (5),
  Fig. 1, Remark 2):
  - `Papers.arxiv_2511_02951.subtreeSubmatrix`,
    `Papers.arxiv_2511_02951.extendedParityCheck`,
    `Papers.arxiv_2511_02951.extendedSyndrome`: stacked matrix $H^{(t)} = [H; H_t]$.
  - `Papers.arxiv_2511_02951.checkedBy_extendedParityCheck`,
    `Papers.arxiv_2511_02951.generatedBy_extendedParityCheck`,
    `Papers.arxiv_2511_02951.rank_extendedParityCheck`,
    `Papers.arxiv_2511_02951.satisfiesSyndrome_extendedParityCheck_iff`: proof that adding
    redundant subtree rows preserves the code, the dual stabilizer row space, the matrix rank,
    and the set of valid error patterns matching the syndrome.
- **Maximal subtree construction and Lemma 2 (Subtree Size Bound)** (Section III.A, Algorithm 2,
  Lemma 2, Section V.B):
  - `Papers.arxiv_2511_02951.coveredVars`, `Papers.arxiv_2511_02951.IsCheckSubtree`,
    `Papers.arxiv_2511_02951.IsMaximalCheckSubtree`: check-node subtrees grown by breadth-first
    single-variable-overlap expansion in the Tanner graph.
  - `Papers.arxiv_2511_02951.card_coveredVars_of_isCheckSubtree`: exact variable coverage
    $|N(t)| = 1 + (w - 1)|t|$ for any check subtree $t$ in a $w$-check-regular Tanner graph.
  - `Papers.arxiv_2511_02951.subtree_size_bound_nat`,
    `Papers.arxiv_2511_02951.subtree_size_bound_real`,
    `Papers.arxiv_2511_02951.subtree_size_bound_gb_weight_six`,
    `Papers.arxiv_2511_02951.extendedParityCheck_rows_bound_gb_weight_six`,
    `Papers.arxiv_2511_02951.subtree_size_bound_of_acyclic_incidence`: Lemma 2 proving
    $|t| \le (|V_v| - 1)/(w - 1)$, its specialization $|t| \le (2|V_c| - 1)/5 \le 0.4|V_c|$ for
    $w = 6$ generalized bicycle codes, and the $1.4|V_c|$ row bound of Section V.B.
- **Frequency-Weighted Scoring (FWS) and MBBP-LD Decoder** (Section III.B, Algorithm 1):
  - `Papers.arxiv_2511_02951.candidateFreq`, `Papers.arxiv_2511_02951.fwsScore`,
    `Papers.arxiv_2511_02951.fwsDecision`, `Papers.arxiv_2511_02951.mbbpCandidateList`,
    `Papers.arxiv_2511_02951.mbbpDecode`: FWS decision rule maximizing
    $|\{e' \in \mathcal{L} : e' = e\}| / (w_H(e) + 1)$ over $\mathcal{L}$ (returning $0$ on empty
    list), $\arg\max$ optimality `fwsScore_le_fwsScore_fwsDecision`, and syndrome validity
    `mbbpDecode_satisfiesSyndrome`.

## Source correspondence

- `MAin_file.tex`:
  - Section II.B Eqs. (2)–(3) (lines 373–384): `tannerGraph`, `channelLLR`, `bpCheckToVar`,
    `bpVarToCheck`, `bpPosteriorLLR`, `bpHardDecision`, `SatisfiesSyndrome`.
  - Section III.A Eq. (5) & Fig. 1 & Remark 2 (lines 450–523, 606–608):
    `subtreeSubmatrix`, `extendedParityCheck`, `checkedBy_extendedParityCheck`,
    `generatedBy_extendedParityCheck`, `satisfiesSyndrome_extendedParityCheck_iff`.
  - Algorithm 1 & Section III.B (lines 524–547, 613–638):
    `candidateFreq`, `fwsScore`, `fwsScore_denom_pos`, `fwsDecision`, `fwsDecision_nil`,
    `fwsDecision_mem`, `fwsScore_le_fwsScore_fwsDecision`, `mbbpCandidateList`, `mbbpDecode`,
    `mbbpDecode_satisfiesSyndrome`.
  - Algorithm 2 & Lemma 2 & Section V.B (lines 548–597, 836–841): `coveredVars`,
    `IsCheckSubtree`, `IsMaximalCheckSubtree`, `card_coveredVars_of_isCheckSubtree`,
    `subtree_size_bound_nat`, `subtree_size_bound_real`, `subtree_size_bound_gb_weight_six`,
    `extendedParityCheck_rows_bound_gb_weight_six`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2511_02951

/-! ### Section II.B: Tanner Graphs and Belief Propagation (BP) Decoding -/

section TannerGraph

variable {F Vc Vv : Type*}

section NeighborSets

variable [Zero F] [DecidableEq F]

/-- The variable-node neighborhood $N(c) = \{v \in V_v : H_{c,v} \neq 0\}$ of a check node
$c \in V_c$ in the Tanner graph of $H$ (Section II.B, line 374). -/
@[expose]
def checkNeighbors [Fintype Vv] (H : Matrix Vc Vv F) (c : Vc) : Finset Vv :=
  Finset.univ.filter (fun v ↦ H c v ≠ 0)

/-- The check-node neighborhood $N(v) = \{c \in V_c : H_{c,v} \neq 0\}$ of a variable node
$v \in V_v$ in the Tanner graph of $H$ (Section II.B, line 374). -/
def varNeighbors [Fintype Vc] (H : Matrix Vc Vv F) (v : Vv) : Finset Vc :=
  Finset.univ.filter (fun c ↦ H c v ≠ 0)

/-- Membership in `checkNeighbors H c` holds iff $H_{c,v} \neq 0$. -/
@[simp, grind =]
theorem mem_checkNeighbors_iff [Fintype Vv] {H : Matrix Vc Vv F} {c : Vc} {v : Vv} :
    v ∈ checkNeighbors H c ↔ H c v ≠ 0 := by
  simp [checkNeighbors]

/-- Membership in `varNeighbors H v` holds iff $H_{c,v} \neq 0$. -/
@[simp, grind =]
theorem mem_varNeighbors_iff [Fintype Vc] {H : Matrix Vc Vv F} {v : Vv} {c : Vc} :
    c ∈ varNeighbors H v ↔ H c v ≠ 0 := by
  simp [varNeighbors]

/-- Bipartite incidence symmetry: $v \in N(c)$ iff $c \in N(v)$. -/
theorem mem_checkNeighbors_iff_mem_varNeighbors [Fintype Vc] [Fintype Vv]
    (H : Matrix Vc Vv F) (c : Vc) (v : Vv) :
    v ∈ checkNeighbors H c ↔ c ∈ varNeighbors H v := by
  rw [mem_checkNeighbors_iff, mem_varNeighbors_iff]

/-- Double-counting the edges of the Tanner graph across check nodes and variable nodes
(Remark 1, line 602: $|E| = \sum_{c \in V_c} |N(c)| = \sum_{v \in V_v} |N(v)|$). -/
theorem sum_card_checkNeighbors_eq_sum_card_varNeighbors [Fintype Vc] [Fintype Vv]
    (H : Matrix Vc Vv F) :
    ∑ c : Vc, (checkNeighbors H c).card = ∑ v : Vv, (varNeighbors H v).card := by
  simp_rw [checkNeighbors, varNeighbors, Finset.card_filter]
  exact Finset.sum_comm

omit [DecidableEq F] in
/-- The bipartite Tanner graph $\mathcal{G} = (V_c \cup V_v, E)$ of a parity-check matrix $H$,
modeled on the disjoint union `Vc ⊕ Vv` (Section II.B, line 374). -/
@[expose]
def tannerGraph (H : Matrix Vc Vv F) : SimpleGraph (Vc ⊕ Vv) where
  Adj x y :=
    match x, y with
    | Sum.inl c, Sum.inr v => H c v ≠ 0
    | Sum.inr v, Sum.inl c => H c v ≠ 0
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

omit [DecidableEq F] in
/-- Adjacency between a check node `Sum.inl c` and a variable node `Sum.inr v` in `tannerGraph H`.
-/
@[simp, grind =]
theorem tannerGraph_adj_inl_inr (H : Matrix Vc Vv F) (c : Vc) (v : Vv) :
    (tannerGraph H).Adj (Sum.inl c) (Sum.inr v) ↔ H c v ≠ 0 := Iff.rfl

omit [DecidableEq F] in
/-- Adjacency between a variable node `Sum.inr v` and a check node `Sum.inl c` in `tannerGraph H`.
-/
@[simp, grind =]
theorem tannerGraph_adj_inr_inl (H : Matrix Vc Vv F) (v : Vv) (c : Vc) :
    (tannerGraph H).Adj (Sum.inr v) (Sum.inl c) ↔ H c v ≠ 0 := Iff.rfl

omit [DecidableEq F] in
/-- No two check nodes are adjacent in the bipartite Tanner graph. -/
@[simp]
theorem not_tannerGraph_adj_inl_inl (H : Matrix Vc Vv F) (c₁ c₂ : Vc) :
    ¬(tannerGraph H).Adj (Sum.inl c₁) (Sum.inl c₂) :=
  fun h ↦ h

omit [DecidableEq F] in
/-- No two variable nodes are adjacent in the bipartite Tanner graph. -/
@[simp]
theorem not_tannerGraph_adj_inr_inr (H : Matrix Vc Vv F) (v₁ v₂ : Vv) :
    ¬(tannerGraph H).Adj (Sum.inr v₁) (Sum.inr v₂) :=
  fun h ↦ h

/-- A parity-check matrix $H$ (and its Tanner graph) is check-regular of degree $w$ if every
check node $c \in V_c$ is adjacent to exactly $w$ variable nodes (Lemma 2, line 576). -/
@[expose]
def IsCheckRegular [Fintype Vv] (H : Matrix Vc Vv F) (w : ℕ) : Prop :=
  ∀ c : Vc, (checkNeighbors H c).card = w

/-- Unfolding lemma for `IsCheckRegular`. -/
@[grind =]
theorem isCheckRegular_iff [Fintype Vv] (H : Matrix Vc Vv F) (w : ℕ) :
    IsCheckRegular H w ↔ ∀ c : Vc, (checkNeighbors H c).card = w := Iff.rfl

/-- In a $w$-check-regular Tanner graph, the total number of edges is $w |V_c|$
(Remark 1, line 602). -/
theorem sum_card_checkNeighbors_of_isCheckRegular [Fintype Vc] [Fintype Vv]
    {H : Matrix Vc Vv F} {w : ℕ} (hreg : IsCheckRegular H w) :
    ∑ c : Vc, (checkNeighbors H c).card = Fintype.card Vc * w := by
  simp [hreg (c := _)]

/-- For any row index $c$, the cardinality of `checkNeighbors H c` equals the Hamming weight
`hammingNorm (H.row c)` of row $c$. -/
theorem card_checkNeighbors_eq_hammingNorm_row [Fintype Vv] (H : Matrix Vc Vv F) (c : Vc) :
    (checkNeighbors H c).card = hammingNorm (H.row c) := rfl

end NeighborSets

end TannerGraph

/-! ### Section II.B: Belief Propagation (BP) Message Passing Equations -/

section BeliefPropagation

variable {F Vc Vv : Type*} [Zero F] [DecidableEq F]

/-- Initial channel log-likelihood ratio $\mu = \log\frac{1 - p}{p}$ for physical error
probability $p$ (Section II.B, line 375). -/
@[expose]
def channelLLR (p : ℝ) : ℝ :=
  Real.log ((1 - p) / p)

/-- Defining equation for `channelLLR`. -/
theorem channelLLR_def (p : ℝ) : channelLLR p = Real.log ((1 - p) / p) := rfl

/-- At the symmetric crossover probability $p = 1/2$, the initial channel LLR vanishes. -/
theorem channelLLR_half : channelLLR (1 / 2 : ℝ) = 0 := by
  unfold channelLLR
  norm_num

/-- In the low-noise regime $0 < p < 1/2$, the initial channel LLR $\mu = \log\frac{1-p}{p}$ is
strictly positive. -/
theorem channelLLR_pos_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < channelLLR p := by
  unfold channelLLR
  apply Real.log_pos
  rw [one_lt_div hp0]
  linarith

/-- Real inverse hyperbolic tangent $\tanh^{-1}(x) = \frac{1}{2}\log\frac{1 + x}{1 - x}$ used in
the BP check-to-variable update (Eq. (2), line 378). -/
@[expose]
def atanhReal (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

/-- Defining equation for `atanhReal`. -/
theorem atanhReal_def (x : ℝ) : atanhReal x = (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := rfl

/-- `atanhReal 0 = 0`. -/
@[simp]
theorem atanhReal_zero : atanhReal 0 = 0 := by
  unfold atanhReal
  norm_num

/-- Belief propagation check-to-variable message update
$m^{(t+1)}_{c \to v} = 2 \tanh^{-1} \prod_{v' \in N(c) \setminus \{v\}}
\tanh(\frac{1}{2} m^{(t)}_{v' \to c})$ (Eq. (2), line 378). -/
def bpCheckToVar [Fintype Vv] [DecidableEq Vv] (H : Matrix Vc Vv F)
    (m_v2c : Vv → Vc → ℝ) (c : Vc) (v : Vv) : ℝ :=
  2 * atanhReal (∏ v' ∈ (checkNeighbors H c).erase v, Real.tanh (m_v2c v' c / 2))

/-- Belief propagation variable-to-check message update
$m^{(t+1)}_{v \to c} = \mu_v + \sum_{c' \in N(v) \setminus \{c\}} m^{(t)}_{c' \to v}$
(Eq. (3), line 379). -/
def bpVarToCheck [Fintype Vc] [DecidableEq Vc] (H : Matrix Vc Vv F)
    (μ : Vv → ℝ) (m_c2v : Vc → Vv → ℝ) (v : Vv) (c : Vc) : ℝ :=
  μ v + ∑ c' ∈ (varNeighbors H v).erase c, m_c2v c' v

/-- Belief propagation posterior log-likelihood ratio
$m^{(t)}_v = \mu_v + \sum_{c \in N(v)} m^{(t)}_{c \to v}$ (Section II.B, line 382). -/
def bpPosteriorLLR [Fintype Vc] (H : Matrix Vc Vv F)
    (μ : Vv → ℝ) (m_c2v : Vc → Vv → ℝ) (v : Vv) : ℝ :=
  μ v + ∑ c ∈ varNeighbors H v, m_c2v c v

/-- For any check node $c \in N(v)$, the posterior LLR at variable node $v$ decomposes as the sum
of the outgoing variable-to-check message `bpVarToCheck H μ m_c2v v c` and the incoming
check-to-variable message `m_c2v c v`. -/
theorem bpPosteriorLLR_eq_bpVarToCheck_add [Fintype Vc] [DecidableEq Vc]
    (H : Matrix Vc Vv F) (μ : Vv → ℝ) (m_c2v : Vc → Vv → ℝ) {v : Vv} {c : Vc}
    (hc : c ∈ varNeighbors H v) :
    bpPosteriorLLR H μ m_c2v v = bpVarToCheck H μ m_c2v v c + m_c2v c v := by
  unfold bpPosteriorLLR bpVarToCheck
  rw [← Finset.add_sum_erase _ _ hc]
  ring

/-- Hard-decision rule mapping posterior LLRs to binary error estimates:
$\hat{e}_v = 0$ if $m_v \ge 0$, and $\hat{e}_v = 1$ otherwise (Section II.B, line 383). -/
def bpHardDecision (m_post : Vv → ℝ) (v : Vv) : ZMod 2 :=
  if 0 ≤ m_post v then 0 else 1

/-- Coordinate evaluation of `bpHardDecision` when $m_v \ge 0$. -/
@[simp]
theorem bpHardDecision_of_nonneg {m_post : Vv → ℝ} {v : Vv} (h : 0 ≤ m_post v) :
    bpHardDecision m_post v = 0 := by
  unfold bpHardDecision
  simp [h]

/-- Coordinate evaluation of `bpHardDecision` when $m_v < 0$. -/
@[simp]
theorem bpHardDecision_of_neg {m_post : Vv → ℝ} {v : Vv} (h : m_post v < 0) :
    bpHardDecision m_post v = 1 := by
  unfold bpHardDecision
  simp [not_le.mpr h]

/-- Syndrome satisfaction (convergence) predicate: an estimated error vector $e$ converges under
parity-check matrix $H$ and measured syndrome $s$ when $H e = s$ (Section II.B, line 383). -/
@[expose]
def SatisfiesSyndrome {R : Type*} [Semiring R] [Fintype Vv]
    (H : Matrix Vc Vv R) (s : Vc → R) (e : Vv → R) : Prop :=
  H *ᵥ e = s

/-- Unfolding lemma for `SatisfiesSyndrome`. -/
@[simp, grind =]
theorem satisfiesSyndrome_iff {R : Type*} [Semiring R] [Fintype Vv]
    (H : Matrix Vc Vv R) (s : Vc → R) (e : Vv → R) :
    SatisfiesSyndrome H s e ↔ H *ᵥ e = s := Iff.rfl

/-- For the zero syndrome $s = 0$ over a field $K$, `SatisfiesSyndrome H 0 e` holds iff
$e \in H.\mathrm{checkedBy}$. -/
theorem satisfiesSyndrome_zero_iff_mem_checkedBy {K : Type*} [Field K] [Fintype Vv]
    (H : Matrix Vc Vv K) (e : Vv → K) :
    SatisfiesSyndrome H 0 e ↔ e ∈ H.checkedBy := by
  rw [satisfiesSyndrome_iff, Matrix.mem_checkedBy_iff]

end BeliefPropagation

/-! ### Section III.A: Redundant Subtree Parity-Check Extension and Code Invariance -/

section RedundantExtension

variable {F Vc Vv : Type*}

/-- The local submatrix $H_t$ of $H$ formed by the check rows in $t \subseteq V_c$
(Section III.A, line 452). -/
@[expose]
def subtreeSubmatrix (H : Matrix Vc Vv F) (t : Finset Vc) : Matrix t Vv F :=
  H.submatrix Subtype.val id

/-- Defining equation for `subtreeSubmatrix`. -/
theorem subtreeSubmatrix_def (H : Matrix Vc Vv F) (t : Finset Vc) :
    subtreeSubmatrix H t = H.submatrix Subtype.val id := rfl

/-- Entry evaluation of `subtreeSubmatrix H t`. -/
@[simp, grind =]
theorem subtreeSubmatrix_apply (H : Matrix Vc Vv F) (t : Finset Vc) (c : t) (v : Vv) :
    subtreeSubmatrix H t c v = H c.1 v := rfl

/-- The extended parity-check matrix $H^{(t)} = \begin{bmatrix} H \\ H_t \end{bmatrix}$ obtained by
appending the redundant subtree submatrix $H_t$ to $H$ (Eq. (5), line 454). -/
@[expose]
def extendedParityCheck (H : Matrix Vc Vv F) (t : Finset Vc) :
    Matrix (Vc ⊕ t) Vv F :=
  Matrix.fromRows H (subtreeSubmatrix H t)

/-- Defining equation for `extendedParityCheck`. -/
theorem extendedParityCheck_def (H : Matrix Vc Vv F) (t : Finset Vc) :
    extendedParityCheck H t = Matrix.fromRows H (subtreeSubmatrix H t) := rfl

/-- The extended syndrome vector $s^{(t)} = (s, s|_t)$ corresponding to $H^{(t)} = [H; H_t]$. -/
def extendedSyndrome (t : Finset Vc) (s : Vc → F) : Vc ⊕ t → F :=
  Sum.elim s (fun c : t ↦ s c.1)

/-- Matrix-vector product of `extendedParityCheck H t` with $e$ splits into $H e$ and
$(H e)|_t$. -/
@[simp]
theorem extendedParityCheck_mulVec [Semiring F] [Fintype Vv]
    (H : Matrix Vc Vv F) (t : Finset Vc) (e : Vv → F) :
    extendedParityCheck H t *ᵥ e = extendedSyndrome t (H *ᵥ e) := by
  ext (c | c) <;> rfl

/-- **Syndrome Equivalence under Redundant Subtree Layering** (Section III.A, Remark 2,
lines 348, 606–608):
An error vector $e$ satisfies the extended syndrome equation $H^{(t)} e = s^{(t)}$ if and only if
it satisfies the original syndrome equation $H e = s$. Consequently, adding redundant subtree rows
introduces no additional constraints and preserves the set of valid error patterns (and hence
maximum-likelihood decoding over valid error patterns). -/
theorem satisfiesSyndrome_extendedParityCheck_iff [Semiring F] [Fintype Vv]
    (H : Matrix Vc Vv F) (t : Finset Vc) (s : Vc → F) (e : Vv → F) :
    SatisfiesSyndrome (extendedParityCheck H t) (extendedSyndrome t s) e ↔
      SatisfiesSyndrome H s e := by
  simp only [satisfiesSyndrome_iff, extendedParityCheck_mulVec]
  constructor
  · intro h
    ext c
    exact congrFun h (Sum.inl c)
  · rintro rfl
    rfl

/-- **Code Invariance under Redundant Subtree Layering** (Section III.A, line 348):
Appending redundant subtree rows $H_t$ to $H$ does not alter the linear code checked by $H$:
`(extendedParityCheck H t).checkedBy = H.checkedBy`. -/
@[simp]
theorem checkedBy_extendedParityCheck [Field F] [Fintype Vv]
    (H : Matrix Vc Vv F) (t : Finset Vc) :
    (extendedParityCheck H t).checkedBy = H.checkedBy := by
  ext e
  have h0 : extendedSyndrome t (0 : Vc → F) = 0 := by ext (c | c) <;> rfl
  rw [← satisfiesSyndrome_zero_iff_mem_checkedBy, ← satisfiesSyndrome_zero_iff_mem_checkedBy,
    ← h0, satisfiesSyndrome_extendedParityCheck_iff]

/-- **Dual Code / Stabilizer Row-Space Invariance** (Section III.A, line 348 & Remark 2 line 607):
The rows of $H^{(t)} = [H; H_t]$ span the exact same dual code (stabilizer space) as $H$:
`(extendedParityCheck H t).generatedBy = H.generatedBy`. -/
@[simp]
theorem generatedBy_extendedParityCheck [Field F] [Fintype Vc]
    (H : Matrix Vc Vv F) (t : Finset Vc) :
    (extendedParityCheck H t).generatedBy = H.generatedBy := by
  apply le_antisymm
  · rw [Matrix.generatedBy_le_iff]
    rintro (c | c)
    · exact H.row_mem_generatedBy c
    · exact H.row_mem_generatedBy c.1
  · rw [Matrix.generatedBy_le_iff]
    intro c
    exact (extendedParityCheck H t).row_mem_generatedBy (Sum.inl c)

/-- **Rank Invariance under Redundant Subtree Layering**:
The rank of $H^{(t)} = [H; H_t]$ equals the rank of $H$. -/
@[simp]
theorem rank_extendedParityCheck [Field F] [Fintype Vv]
    (H : Matrix Vc Vv F) (t : Finset Vc) :
    (extendedParityCheck H t).rank = H.rank := by
  have hker : LinearMap.ker (extendedParityCheck H t).mulVecLin = LinearMap.ker H.mulVecLin := by
    rw [← Matrix.checkedBy_def, ← Matrix.checkedBy_def, checkedBy_extendedParityCheck]
  have h1 := (extendedParityCheck H t).mulVecLin.finrank_range_add_finrank_ker
  have h2 := H.mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at h1
  unfold Matrix.rank
  omega

end RedundantExtension

/-! ### Section III.A & Section V.B: Algorithm 2 and Lemma 2 (Subtree Size Bound) -/

section SubtreeSizeBound

variable {F Vc Vv : Type*} [Zero F] [DecidableEq F] [Fintype Vv] [DecidableEq Vc] [DecidableEq Vv]

/-- The set of variable nodes $N(t) = \bigcup_{c \in t} N(c) \subseteq V_v$ covered by a collection
$t$ of check nodes in the Tanner graph of $H$ (Algorithm 2 & Proof of Lemma 2, lines 573, 593). -/
@[expose]
def coveredVars (H : Matrix Vc Vv F) (t : Finset Vc) : Finset Vv :=
  t.biUnion (checkNeighbors H)

omit [DecidableEq Vc] in
/-- Defining equation for `coveredVars`. -/
theorem coveredVars_def (H : Matrix Vc Vv F) (t : Finset Vc) :
    coveredVars H t = t.biUnion (checkNeighbors H) := rfl

omit [DecidableEq Vc] in
/-- A variable node $v$ belongs to `coveredVars H t` iff it is adjacent to some check node
$c \in t$. -/
@[simp, grind =]
theorem mem_coveredVars_iff {H : Matrix Vc Vv F} {t : Finset Vc} {v : Vv} :
    v ∈ coveredVars H t ↔ ∃ c ∈ t, v ∈ checkNeighbors H c :=
  Finset.mem_biUnion

omit [DecidableEq Vc] in
/-- For a single check node $\{c\}$, `coveredVars H {c}` is `checkNeighbors H c`. -/
@[simp]
theorem coveredVars_singleton (H : Matrix Vc Vv F) (c : Vc) :
    coveredVars H {c} = checkNeighbors H c :=
  Finset.singleton_biUnion

/-- Inserting a check node $c'$ into $t$ unions `checkNeighbors H c'` with `coveredVars H t`. -/
@[simp]
theorem coveredVars_insert (H : Matrix Vc Vv F) (c' : Vc) (t : Finset Vc) :
    coveredVars H (insert c' t) = checkNeighbors H c' ∪ coveredVars H t :=
  Finset.biUnion_insert

/-- Inductive characterization of a check-node subtree $t \subseteq V_c$ generated by Algorithm 2
(lines 548–572 and proof of Lemma 2, lines 588–596):
- `single`: a root check node $\{c\}$ forms an initial 1-check subtree (line 558).
- `insert`: an unvisited check node $c' \notin t$ can be added to $t$ without forming a cycle iff
  it is adjacent to the existing subtree via **exactly one** shared variable node in
  `coveredVars H t` (`(checkNeighbors H c' ∩ coveredVars H t).card = 1`, lines 561–563, 589–591). -/
inductive IsCheckSubtree (H : Matrix Vc Vv F) : Finset Vc → Prop
  | single (c : Vc) : IsCheckSubtree H {c}
  | insert {t : Finset Vc} {c' : Vc} (ht : IsCheckSubtree H t) (hc' : c' ∉ t)
      (hshare : (checkNeighbors H c' ∩ coveredVars H t).card = 1) :
      IsCheckSubtree H (insert c' t)

/-- Every check subtree generated by Algorithm 2 is nonempty. -/
theorem IsCheckSubtree.nonempty {H : Matrix Vc Vv F} {t : Finset Vc}
    (ht : IsCheckSubtree H t) : t.Nonempty := by
  induction ht with
  | single c => exact Finset.singleton_nonempty c
  | insert _ _ _ => exact Finset.insert_nonempty _ _

/-- Every check subtree generated by Algorithm 2 contains at least one check node ($|t| \ge 1$). -/
theorem IsCheckSubtree.one_le_card {H : Matrix Vc Vv F} {t : Finset Vc}
    (ht : IsCheckSubtree H t) : 1 ≤ t.card :=
  Finset.Nonempty.card_pos ht.nonempty

/-- **Exact Variable-Node Coverage of a Check Subtree** (Proof of Lemma 2, lines 588–593):
In a Tanner graph with check-regular degree $w \ge 1$, any check subtree $t$ generated by
Algorithm 2 containing $|t|$ check nodes covers exactly $1 + (w - 1)|t|$ variable nodes. -/
theorem card_coveredVars_of_isCheckSubtree {H : Matrix Vc Vv F} {w : ℕ}
    (hreg : IsCheckRegular H w) (hw : 1 ≤ w) {t : Finset Vc} (ht : IsCheckSubtree H t) :
    (coveredVars H t).card = 1 + (w - 1) * t.card := by
  induction ht with
  | single c =>
    rw [coveredVars_singleton, Finset.card_singleton, hreg c]
    omega
  | @insert t c' ht hc' hshare ih =>
    rw [coveredVars_insert, Finset.card_insert_of_notMem hc', Nat.mul_add, Nat.mul_one]
    have hunion := Finset.card_union_add_card_inter (checkNeighbors H c') (coveredVars H t)
    rw [hshare, hreg c', ih] at hunion
    omega

/-- **Variable-Node Capacity Inequality** (Proof of Lemma 2, lines 594–595):
In a Tanner graph with check-regular degree $w \ge 1$, any check subtree $t$ satisfies
$1 + (w - 1)|t| \le |V_v|$. -/
theorem one_add_mul_card_le_card_vars {H : Matrix Vc Vv F} {w : ℕ}
    (hreg : IsCheckRegular H w) (hw : 1 ≤ w) {t : Finset Vc} (ht : IsCheckSubtree H t) :
    1 + (w - 1) * t.card ≤ Fintype.card Vv := by
  rw [← card_coveredVars_of_isCheckSubtree hreg hw ht]
  exact Finset.card_le_univ (coveredVars H t)

/-- **Lemma 2: Subtree Size Bound** (natural-number division form,
Eq. (6), lines 574–580):
For a Tanner graph $\mathcal{G} = (V_c \cup V_v, E)$ with check-regular degree $w > 1$, the number
of check nodes in any subtree $t \in \mathcal{T}$ generated by Algorithm 2 satisfies
$|t| \le (|V_v| - 1) / (w - 1)$. -/
theorem subtree_size_bound_nat {H : Matrix Vc Vv F} {w : ℕ}
    (hreg : IsCheckRegular H w) (hw : 1 < w) {t : Finset Vc} (ht : IsCheckSubtree H t) :
    t.card ≤ (Fintype.card Vv - 1) / (w - 1) := by
  have hle := one_add_mul_card_le_card_vars hreg (by omega) ht
  rw [Nat.mul_comm] at hle
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- **Lemma 2: Subtree Size Bound** (real-valued division form,
Eq. (6), lines 574–580):
For a Tanner graph $\mathcal{G} = (V_c \cup V_v, E)$ with check-regular degree $w > 1$, the number
of check nodes in any subtree $t \in \mathcal{T}$ generated by Algorithm 2 satisfies
$|t| \le \frac{|V_v| - 1}{w - 1}$. -/
theorem subtree_size_bound_real {H : Matrix Vc Vv F} {w : ℕ}
    (hreg : IsCheckRegular H w) (hw : 1 < w) {t : Finset Vc} (ht : IsCheckSubtree H t) :
    (t.card : ℝ) ≤ ((Fintype.card Vv : ℝ) - 1) / ((w : ℝ) - 1) := by
  have hle_nat := one_add_mul_card_le_card_vars hreg (by omega) ht
  have hle : (1 : ℝ) + ((w - 1 : ℕ) : ℝ) * (t.card : ℝ) ≤ (Fintype.card Vv : ℝ) := by
    exact_mod_cast hle_nat
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hle
  have hw_pos : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (1 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    linarith
  rw [le_div_iff₀ hw_pos]
  linarith

/-- **Lemma 2 Specialization to Weight-6 Generalized Bicycle Codes** (Eq. (7), lines 581–585):
For $w = 6$ generalized bicycle (GB) codes where $|V_v| = 2|V_c|$, any subtree $t \in \mathcal{T}$
generated by Algorithm 2 satisfies
$|t| \le \frac{2|V_c| - 1}{5} \le 0.4\,|V_c|$. -/
theorem subtree_size_bound_gb_weight_six [Fintype Vc] {H : Matrix Vc Vv F}
    (hreg : IsCheckRegular H 6) (hgb : Fintype.card Vv = 2 * Fintype.card Vc)
    {t : Finset Vc} (ht : IsCheckSubtree H t) :
    (t.card : ℝ) ≤ (2 * (Fintype.card Vc : ℝ) - 1) / 5 ∧
      (2 * (Fintype.card Vc : ℝ) - 1) / 5 ≤ (0.4 : ℝ) * (Fintype.card Vc : ℝ) := by
  have h1 := subtree_size_bound_real hreg (by decide : 1 < 6) ht
  have hvv : (Fintype.card Vv : ℝ) = 2 * (Fintype.card Vc : ℝ) := by exact_mod_cast hgb
  rw [hvv] at h1
  constructor
  · linarith
  · linarith

/-- **Section V.B Redundant Check-Count Complexity Bound** (Section V.B, lines 837–841):
For a weight-6 code with $|V_v| = 2|V_c|$, the extended parity-check matrix $H^{(t)} = [H; H_t]$
has at most $|V_c| + \frac{2|V_c| - 1}{5} \le 1.4\,|V_c|$ check rows. -/
theorem extendedParityCheck_rows_bound_gb_weight_six [Fintype Vc] {H : Matrix Vc Vv F}
    (hreg : IsCheckRegular H 6) (hgb : Fintype.card Vv = 2 * Fintype.card Vc)
    {t : Finset Vc} (ht : IsCheckSubtree H t) :
    ((Fintype.card Vc + t.card : ℕ) : ℝ) ≤ (1.4 : ℝ) * (Fintype.card Vc : ℝ) := by
  obtain ⟨h1, h2⟩ := subtree_size_bound_gb_weight_six hreg hgb ht
  push_cast
  linarith

omit [DecidableEq Vc] in
/-- **General Bipartite Forest Incidence Form of Lemma 2**:
For any nonempty subset of check nodes $t \subseteq V_c$ in a $w$-check-regular Tanner graph
($w > 1$) whose induced bipartite subgraph on $t \cup N(t)$ satisfies the forest edge-vertex bound
$|E_t| = \sum_{c \in t} |N(c)| \le |t| + |N(t)| - 1$, the number of check nodes satisfies
$1 + (w - 1)|t| \le |N(t)| \le |V_v|$ and $|t| \le \frac{|V_v| - 1}{w - 1}$. -/
theorem subtree_size_bound_of_acyclic_incidence {H : Matrix Vc Vv F} {w : ℕ}
    (hreg : IsCheckRegular H w) (hw : 1 < w) {t : Finset Vc}
    (hforest : ∑ c ∈ t, (checkNeighbors H c).card + 1 ≤ t.card + (coveredVars H t).card) :
    t.card ≤ (Fintype.card Vv - 1) / (w - 1) := by
  have hsum : ∑ c ∈ t, (checkNeighbors H c).card = t.card * w := by
    simp [hreg (c := _)]
  rw [hsum] at hforest
  have hcov : (coveredVars H t).card ≤ Fintype.card Vv :=
    Finset.card_le_univ (coveredVars H t)
  have hmul : t.card * (w - 1) = t.card * w - t.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.le_div_iff_mul_le (by omega), hmul]
  omega

/-- A check subtree $t \subseteq V_c$ is **maximal** (Section III.A, line 450 & Algorithm 2) if no
additional check node $c' \notin t$, together with its adjacent variable nodes, can be included via
a single shared variable node without forming a cycle. -/
@[expose]
def IsMaximalCheckSubtree (H : Matrix Vc Vv F) (t : Finset Vc) : Prop :=
  IsCheckSubtree H t ∧ ∀ c' : Vc, c' ∉ t → (checkNeighbors H c' ∩ coveredVars H t).card ≠ 1

/-- Unfolding lemma for `IsMaximalCheckSubtree`. -/
@[grind =]
theorem isMaximalCheckSubtree_iff (H : Matrix Vc Vv F) (t : Finset Vc) :
    IsMaximalCheckSubtree H t ↔
      IsCheckSubtree H t ∧
        ∀ c' : Vc, c' ∉ t → (checkNeighbors H c' ∩ coveredVars H t).card ≠ 1 := Iff.rfl

end SubtreeSizeBound

/-! ### Section III.B: Frequency-Weighted Scoring (FWS) and Algorithm 1 (MBBP-LD Decoder) -/

section ArgmaxList

variable {Vv : Type*}

/-- Auxiliary selector choosing the highest-scoring candidate from `best :: rest` under scoring
function `score`. -/
@[expose]
def argmaxListAux (score : (Vv → ZMod 2) → ℝ) :
    (Vv → ZMod 2) → List (Vv → ZMod 2) → (Vv → ZMod 2)
  | best, [] => best
  | best, e :: rest =>
    if score best < score e then argmaxListAux score e rest else argmaxListAux score best rest

private lemma argmaxListAux_mem (score : (Vv → ZMod 2) → ℝ) (best : Vv → ZMod 2)
    (rest : List (Vv → ZMod 2)) :
    argmaxListAux score best rest ∈ best :: rest := by
  induction rest generalizing best with
  | nil => exact List.mem_singleton_self best
  | cons e rest ih =>
    unfold argmaxListAux
    split_ifs
    · exact List.mem_cons_of_mem best (ih e)
    · rcases List.mem_cons.mp (ih best) with h | hmem
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem e hmem)

private lemma le_score_argmaxListAux_best (score : (Vv → ZMod 2) → ℝ) (best : Vv → ZMod 2)
    (rest : List (Vv → ZMod 2)) :
    score best ≤ score (argmaxListAux score best rest) := by
  induction rest generalizing best with
  | nil => exact le_rfl
  | cons e rest ih =>
    unfold argmaxListAux
    split_ifs with hlt
    · exact hlt.le.trans (ih e)
    · exact ih best

private lemma le_score_argmaxListAux_of_mem (score : (Vv → ZMod 2) → ℝ) (best : Vv → ZMod 2)
    (rest : List (Vv → ZMod 2)) {x : Vv → ZMod 2} (hx : x ∈ best :: rest) :
    score x ≤ score (argmaxListAux score best rest) := by
  induction rest generalizing best with
  | nil =>
    rcases List.mem_singleton.mp hx with rfl
    exact le_rfl
  | cons e rest ih =>
    rcases List.mem_cons.mp hx with hxb | hx_tail
    · rw [hxb]
      exact le_score_argmaxListAux_best score best (e :: rest)
    · unfold argmaxListAux
      rcases List.mem_cons.mp hx_tail with hxe | hx_rest
      · rw [hxe]
        split_ifs with hlt
        · exact le_score_argmaxListAux_best score e rest
        · exact (not_lt.mp hlt).trans (le_score_argmaxListAux_best score best rest)
      · split_ifs with hlt
        · exact ih e (List.mem_cons_of_mem e hx_rest)
        · exact ih best (List.mem_cons_of_mem best hx_rest)

/-- Candidate list construction phase of **Algorithm 1** (lines 531–540), filtering the parallel
decoder outputs `(e_t, converged_t)` to those that converged. -/
def mbbpCandidateList (outputs : List ((Vv → ZMod 2) × Bool)) : List (Vv → ZMod 2) :=
  (outputs.filter (fun p ↦ p.2)).map Prod.fst

/-- Membership in `mbbpCandidateList outputs` holds iff `(e, true) ∈ outputs`. -/
@[simp, grind =]
theorem mem_mbbpCandidateList_iff {outputs : List ((Vv → ZMod 2) × Bool)} {e : Vv → ZMod 2} :
    e ∈ mbbpCandidateList outputs ↔ (e, true) ∈ outputs := by
  simp [mbbpCandidateList]

end ArgmaxList

section FrequencyWeightedScoring

variable {Vv : Type*} [Fintype Vv]

/-- Frequency $|\{e' \in \mathcal{L} : e' = e\}|$ of a candidate error vector $e$ in the candidate
list $\mathcal{L}$ (Section III.B, line 631). -/
@[expose]
def candidateFreq (L : List (Vv → ZMod 2)) (e : Vv → ZMod 2) : ℕ :=
  L.count e

/-- Defining equation for `candidateFreq`. -/
theorem candidateFreq_def (L : List (Vv → ZMod 2)) (e : Vv → ZMod 2) :
    candidateFreq L e = L.count e := rfl

/-- The frequency of any vector in the empty candidate list is $0$. -/
@[simp]
theorem candidateFreq_nil (e : Vv → ZMod 2) : candidateFreq ([] : List (Vv → ZMod 2)) e = 0 :=
  rfl

/-- The frequency `candidateFreq L e` is strictly positive if and only if $e \in \mathcal{L}$. -/
@[simp]
theorem candidateFreq_pos_iff {L : List (Vv → ZMod 2)} {e : Vv → ZMod 2} :
    0 < candidateFreq L e ↔ e ∈ L :=
  List.count_pos_iff

/-- Frequency-Weighted Scoring (FWS) objective
$\mathrm{score}_{\mathrm{FWS}}(\mathcal{L}, e) = \frac{|\{e' \in \mathcal{L} : e' = e\}|}
{w_H(e) + 1}$ (Section III.B, line 631). -/
@[expose]
def fwsScore (L : List (Vv → ZMod 2)) (e : Vv → ZMod 2) : ℝ :=
  (candidateFreq L e : ℝ) / ((hammingNorm e : ℝ) + 1)

/-- Defining equation for `fwsScore`. -/
theorem fwsScore_def (L : List (Vv → ZMod 2)) (e : Vv → ZMod 2) :
    fwsScore L e = (candidateFreq L e : ℝ) / ((hammingNorm e : ℝ) + 1) := rfl

/-- The FWS denominator $w_H(e) + 1$ is strictly positive even when $w_H(e) = 0$, avoiding
division by zero (Section III.B, line 634). -/
theorem fwsScore_denom_pos (e : Vv → ZMod 2) : 0 < (hammingNorm e : ℝ) + 1 := by
  positivity

/-- The FWS score of any vector is nonnegative. -/
theorem fwsScore_nonneg (L : List (Vv → ZMod 2)) (e : Vv → ZMod 2) :
    0 ≤ fwsScore L e := by
  unfold fwsScore
  positivity

/-- The FWS score is strictly positive if and only if $e \in \mathcal{L}$. -/
theorem fwsScore_pos_iff_mem {L : List (Vv → ZMod 2)} {e : Vv → ZMod 2} :
    0 < fwsScore L e ↔ e ∈ L := by
  rw [fwsScore_def, div_pos_iff_of_pos_right (fwsScore_denom_pos e), Nat.cast_pos,
    candidateFreq_pos_iff]

/-- For candidates of equal Hamming weight, FWS rewards candidates produced more frequently across
parallel BP instances (Section III.B, line 633). -/
theorem fwsScore_le_of_freq_le {L : List (Vv → ZMod 2)} {e₁ e₂ : Vv → ZMod 2}
    (hfreq : candidateFreq L e₁ ≤ candidateFreq L e₂)
    (hwt : hammingNorm e₁ = hammingNorm e₂) :
    fwsScore L e₁ ≤ fwsScore L e₂ := by
  unfold fwsScore
  rw [hwt]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hfreq) (fwsScore_denom_pos e₂).le

/-- For candidates in $\mathcal{L}$ of equal frequency, FWS strictly penalizes higher Hamming
weight errors (Section III.B, line 633). -/
theorem fwsScore_lt_of_hammingNorm_lt {L : List (Vv → ZMod 2)} {e₁ e₂ : Vv → ZMod 2}
    (he₁ : e₁ ∈ L) (hfreq : candidateFreq L e₁ = candidateFreq L e₂)
    (hwt : hammingNorm e₁ < hammingNorm e₂) :
    fwsScore L e₂ < fwsScore L e₁ := by
  unfold fwsScore
  rw [← hfreq]
  have hnum : (0 : ℝ) < (candidateFreq L e₁ : ℝ) := by
    exact_mod_cast candidateFreq_pos_iff.mpr he₁
  have hden : (hammingNorm e₁ : ℝ) + 1 < (hammingNorm e₂ : ℝ) + 1 := by
    have : (hammingNorm e₁ : ℝ) < (hammingNorm e₂ : ℝ) := by exact_mod_cast hwt
    linarith
  exact div_lt_div_of_pos_left hnum (fwsScore_denom_pos e₁) hden

/-- **Frequency-Weighted Scoring Decision Maker** $f_{\mathrm{DM}}^{\mathrm{FWS}}(\mathcal{L})$
(Section III.B, lines 630–637):
Selects $\arg\max_{e \in \mathcal{L}} \frac{|\{e' \in \mathcal{L} : e' = e\}|}{w_H(e) + 1}$ when
$\mathcal{L}$ is nonempty, and returns the all-zero error vector $0$ if no decoder converges
($\mathcal{L} = \emptyset$, line 637). -/
@[expose]
def fwsDecision (L : List (Vv → ZMod 2)) : Vv → ZMod 2 :=
  match L with
  | [] => 0
  | e :: rest => argmaxListAux (fwsScore L) e rest

/-- When no decoder converges ($\mathcal{L} = []$), `fwsDecision` returns the all-zero error vector
(Section III.B, line 637). -/
@[simp]
theorem fwsDecision_nil : fwsDecision ([] : List (Vv → ZMod 2)) = 0 := rfl

/-- On a singleton candidate list $[e]$, `fwsDecision [e]` returns $e$. -/
@[simp]
theorem fwsDecision_singleton (e : Vv → ZMod 2) :
    fwsDecision [e] = e := rfl

/-- When at least one parallel decoder converges ($\mathcal{L} \neq []$), `fwsDecision L` belongs
to the candidate list $\mathcal{L}$. -/
theorem fwsDecision_mem {L : List (Vv → ZMod 2)} (hL : L ≠ []) :
    fwsDecision L ∈ L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons e rest => exact argmaxListAux_mem (fwsScore (e :: rest)) e rest

/-- **Optimality of `fwsDecision`** (Section III.B, line 631):
Every candidate $e \in \mathcal{L}$ has FWS score at most the FWS score of `fwsDecision L`:
$f_{\mathrm{DM}}^{\mathrm{FWS}}(\mathcal{L}) \in \arg\max_{e \in \mathcal{L}}
\mathrm{score}_{\mathrm{FWS}}(\mathcal{L}, e)$. -/
theorem fwsScore_le_fwsScore_fwsDecision {L : List (Vv → ZMod 2)} {e : Vv → ZMod 2}
    (he : e ∈ L) :
    fwsScore L e ≤ fwsScore L (fwsDecision L) := by
  cases L with
  | nil => cases he
  | cons head rest => exact le_score_argmaxListAux_of_mem (fwsScore (head :: rest)) head rest he

/-- Complete **MBBP-LD Decoder** via Decision-Maker $f_{\mathrm{DM}}^{\mathrm{FWS}}$
(**Algorithm 1**, lines 524–547). -/
@[expose]
def mbbpDecode (outputs : List ((Vv → ZMod 2) × Bool)) : Vv → ZMod 2 :=
  fwsDecision (mbbpCandidateList outputs)

/-- Defining equation for `mbbpDecode`. -/
theorem mbbpDecode_def (outputs : List ((Vv → ZMod 2) × Bool)) :
    mbbpDecode outputs = fwsDecision (mbbpCandidateList outputs) := rfl

/-- **Syndrome Soundness of MBBP-LD Decoding** (Algorithm 1 & Remark 2):
If every converged parallel decoder output $(e_t, \mathrm{true})$ in `outputs` satisfies its
extended subtree parity-check syndrome $H^{(t)} e_t = s^{(t)}$ (and hence $H e_t = s$), and at
least one parallel decoder converges, then the final MBBP-LD estimate `mbbpDecode outputs`
satisfies the syndrome equation $H \hat{e} = s$. -/
theorem mbbpDecode_satisfiesSyndrome {Vc : Type*} (H : Matrix Vc Vv (ZMod 2))
    (s : Vc → ZMod 2) (outputs : List ((Vv → ZMod 2) × Bool))
    (hconv_sound : ∀ e : Vv → ZMod 2, (e, true) ∈ outputs → SatisfiesSyndrome H s e)
    (hnonempty : mbbpCandidateList outputs ≠ []) :
    SatisfiesSyndrome H s (mbbpDecode outputs) :=
  hconv_sound (mbbpDecode outputs)
    (mem_mbbpCandidateList_iff.mp (fwsDecision_mem hnonempty))

/-- Stopping-threshold termination condition for MBBP-LD (Remark 2, line 608 & Section V.B,
line 842): decoding terminates once the fraction of converged parallel decoders reaches
$\tau \in (0, 1]$. -/
@[expose]
def ReachesStoppingThreshold (totalDecoders convergedDecoders : ℕ) (τ : ℝ) : Prop :=
  τ * (totalDecoders : ℝ) ≤ (convergedDecoders : ℝ)

/-- Unfolding lemma for `ReachesStoppingThreshold`. -/
@[simp, grind =]
theorem reachesStoppingThreshold_iff (totalDecoders convergedDecoders : ℕ) (τ : ℝ) :
    ReachesStoppingThreshold totalDecoders convergedDecoders τ ↔
      τ * (totalDecoders : ℝ) ≤ (convergedDecoders : ℝ) := Iff.rfl

end FrequencyWeightedScoring

end Papers.arxiv_2511_02951
