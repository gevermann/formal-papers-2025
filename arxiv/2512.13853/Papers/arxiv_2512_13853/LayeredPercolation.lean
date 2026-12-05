module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.FeedforwardNetwork
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.HasLaw

/-!
# Rectangular Layered Percolation Models and Dropout Filter Laws

This module formalizes Section 2.3
of Finley Devlin and Jaron Sanders, *Dropout Neural Network Training Viewed from a Percolation
Perspective* (`arXiv:2512.13853v3`), together with the probability mass function (`PMF`) and
`HasLaw` bridges connecting rectangular layered bond/site percolation to dropconnect and original
dropout filters.

## Main declarations

- `Papers.arxiv_2512_13853.RectVertex`, `Papers.arxiv_2512_13853.rectLayeredDigraph`:
  canonical $W \times L$ rectangular layered digraph $H = (V, E)$ (`background.tex:207`).
- `Papers.arxiv_2512_13853.BondConfig`, `Papers.arxiv_2512_13853.bondSubdigraph`,
  `Papers.arxiv_2512_13853.bondLayerProbWeight`, `Papers.arxiv_2512_13853.bondProbWeight`,
  `Papers.arxiv_2512_13853.bondStepReachable`, `Papers.arxiv_2512_13853.bondReachableAt`,
  `Papers.arxiv_2512_13853.bondConnectedOutputs`,
  `Papers.arxiv_2512_13853.mem_bondConnectedOutputs_iff_reflTransGen`: bond percolation model
  $G^{\mathrm{bond}}(p, W, L)$, edge-retained subdigraph, and reachable output set
  $\mathcal{C}(G)$.
- `Papers.arxiv_2512_13853.SiteConfig`, `Papers.arxiv_2512_13853.isSiteVertexRetained`,
  `Papers.arxiv_2512_13853.siteInducedDigraph`, `Papers.arxiv_2512_13853.siteLayerProbWeight`,
  `Papers.arxiv_2512_13853.siteProbWeight`, `Papers.arxiv_2512_13853.siteStepReachable`,
  `Papers.arxiv_2512_13853.siteHiddenReachableAt`,
  `Papers.arxiv_2512_13853.siteConnectedOutputs`,
  `Papers.arxiv_2512_13853.mem_siteConnectedOutputs_iff_reflTransGen`: site percolation model
  $G^{\mathrm{site}}(p, W, L)$, vertex-induced subdigraph, and reachable output set
  $\mathcal{C}(G)$.
- `Papers.arxiv_2512_13853.bondFilterParams`, `Papers.arxiv_2512_13853.siteToBondConfig`,
  `Papers.arxiv_2512_13853.siteFilterParams`,
  `Papers.arxiv_2512_13853.bondSubdigraph_siteToBondConfig`,
  `Papers.arxiv_2512_13853.connectivityDigraph_siteFilterParams_adj_iff`,
  `Papers.arxiv_2512_13853.connectedOutputs_bondFilterParams`,
  `Papers.arxiv_2512_13853.connectedOutputs_siteFilterParams`: exact edge-for-edge and
  output-reachability identification of the connectivity graphs of dropconnect and
  original-dropout filter realizations on constant-width neural networks with bond and site
  percolation (`bondSubdigraph`, `siteInducedDigraph`, `bondConnectedOutputs`, and
  `siteConnectedOutputs`).
- `Papers.arxiv_2512_13853.thetaBond`, `Papers.arxiv_2512_13853.thetaSite`,
  `Papers.arxiv_2512_13853.critThreshold`, `Papers.arxiv_2512_13853.bondCritThreshold`,
  `Papers.arxiv_2512_13853.siteCritThreshold`: percolation functions and critical thresholds
  (`\label{def:2:percolation_function}`, `background.tex:307`).
- `Papers.arxiv_2512_13853.bondPercolationPMF`, `Papers.arxiv_2512_13853.sitePercolationPMF`,
  `Papers.arxiv_2512_13853.dropconnectPMF`, `Papers.arxiv_2512_13853.siteDropoutPMF`,
  `Papers.arxiv_2512_13853.hasLaw_dropconnectPMF_real_pathEvent`,
  `Papers.arxiv_2512_13853.hasLaw_siteDropoutPMF_real_pathEvent`: discrete laws on `PMF` and
  `ProbabilityTheory.HasLaw` bridges equating $\mathbb{P}(\lvert \mathcal{C}(G(F(\cdot, f))) \rvert
  > 0)$ to $\theta^{\mathrm{bond}}(p, W, L)$ and $\theta^{\mathrm{site}}(p, W, L)$.

## Source correspondence

- `background.tex`:
  `\label{sec:2:perc:model}`, Rectangular Layered Network
  (lines 207–215), `\label{def:rect_layered_perc}` (lines 227–240),
  `\label{def:2:percolation_function}` (lines 267–282), Critical percolation threshold
  (lines 307–317), and lines 151–153, 242–259 (equivalence between dropconnect/original dropout
  connectivity graphs and bond/site percolation).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators ENNReal
open MeasureTheory Filter ProbabilityTheory

/-! ### Section 2.3: Rectangular Layered Networks, Bond & Site Percolation, and Crossing -/

/-- Vertex $v_{(i, \ell)} \in \{1, \dots, W\} \times \{0, \dots, L + 1\}$ of the $W \times L$
rectangular layered network (`background.tex:207`). -/
abbrev RectVertex (W L : ℕ) : Type :=
  Fin W × Fin (L + 2)

/-- Canonical $W \times L$ rectangular layered digraph $H = (V, E)$ (`background.tex:207`),
with $L + 2$ layers of $W$ vertices each and directed edges from every vertex $(i, \ell)$ in layer
$\ell$ to every vertex $(j, \ell + 1)$ in layer $\ell + 1$ for $\ell = 0, \dots, L$. -/
def rectLayeredDigraph (W L : ℕ) : Digraph (RectVertex W L) where
  Adj u v :=
    ∃ (ℓ : Fin (L + 1)) (i j : Fin W), u = (i, ℓ.castSucc) ∧ v = (j, ℓ.succ)

@[simp]
lemma rectLayeredDigraph_adj (W L : ℕ) (u v : RectVertex W L) :
    (rectLayeredDigraph W L).Adj u v ↔
      ∃ (ℓ : Fin (L + 1)) (i j : Fin W), u = (i, ℓ.castSucc) ∧ v = (j, ℓ.succ) := by
  rfl

/-- Edge-retention configuration for the $W \times L$ bond percolation model
$G^{\mathrm{bond}}(p, W, L)$: `cfg ℓ i j = true` indicates
that the directed edge from $(i, \ell)$ to $(j, \ell + 1)$ is retained in $E'$ (with probability
$1 - p$), and `false` indicates that it is deleted (with probability $p$). -/
abbrev BondConfig (W L : ℕ) : Type :=
  Fin (L + 1) → Fin W → Fin W → Bool

/-- Canonical equivalence identifying single-layer edge configurations `Fin W → Fin W → Bool` with
depth-$0$ bond percolation configurations `BondConfig W 0`. -/
def bondConfigZeroEquiv (W : ℕ) : (Fin W → Fin W → Bool) ≃ BondConfig W 0 where
  toFun layer _ := layer
  invFun cfg := cfg 0
  left_inv _ := rfl
  right_inv cfg := by
    ext ℓ i j
    rw [Fin.eq_zero ℓ]

@[simp]
lemma bondConfigZeroEquiv_apply (W : ℕ) (layer : Fin W → Fin W → Bool) (ℓ : Fin 1) :
    bondConfigZeroEquiv W layer ℓ = layer := by
  rfl

/-- Hidden-vertex retention configuration for the $W \times L$ site percolation model
$G^{\mathrm{site}}(p, W, L)$: `cfg ℓ i = true` indicates
that hidden vertex $(i, \ell + 1) \in \{1, \dots, W\} \times \{1, \dots, L\}$ is retained in
$V \setminus U'$ (with probability $1 - p$), and `false` indicates that it belongs to the removed
set $U'$ (with probability $p$). -/
abbrev SiteConfig (W L : ℕ) : Type :=
  Fin L → Fin W → Bool

/-- Edge-retained subdigraph $(V, E')$ of `rectLayeredDigraph W L` induced by a bond percolation
configuration `cfg`. -/
def bondSubdigraph {W L : ℕ} (cfg : BondConfig W L) : Digraph (RectVertex W L) where
  Adj u v :=
    ∃ (ℓ : Fin (L + 1)) (i j : Fin W),
      u = (i, ℓ.castSucc) ∧ v = (j, ℓ.succ) ∧ cfg ℓ i j = true

@[simp]
lemma bondSubdigraph_adj {W L : ℕ} (cfg : BondConfig W L) (u v : RectVertex W L) :
    (bondSubdigraph cfg).Adj u v ↔
      ∃ (ℓ : Fin (L + 1)) (i j : Fin W),
        u = (i, ℓ.castSucc) ∧ v = (j, ℓ.succ) ∧ cfg ℓ i j = true := by
  rfl

/-- Vertex-retention predicate $v \in V \setminus U'$ for `SiteConfig W L`: input ($\ell = 0$)
and output ($\ell = L + 1$) vertices are
always retained, while hidden vertex $(i, \ell + 1)$ ($0 \le \ell < L$) is retained iff
`cfg ⟨ℓ, h⟩ i = true`. -/
def isSiteVertexRetained {W L : ℕ} (cfg : SiteConfig W L) (v : RectVertex W L) : Bool :=
  if v.2.val = 0 then true
  else if hL : v.2.val - 1 < L then cfg ⟨v.2.val - 1, hL⟩ v.1
  else true

lemma isSiteVertexRetained_def {W L : ℕ} (cfg : SiteConfig W L) (v : RectVertex W L) :
    isSiteVertexRetained cfg v =
      if v.2.val = 0 then true
      else if hL : v.2.val - 1 < L then cfg ⟨v.2.val - 1, hL⟩ v.1
      else true := by
  rfl

@[simp]
lemma isSiteVertexRetained_zero {W L : ℕ} (cfg : SiteConfig W L) (i : Fin W) :
    isSiteVertexRetained cfg (i, 0) = true := by
  simp [isSiteVertexRetained]

@[simp]
lemma isSiteVertexRetained_last {W L : ℕ} (cfg : SiteConfig W L) (j : Fin W) :
    isSiteVertexRetained cfg (j, Fin.last (L + 1)) = true := by
  simp [isSiteVertexRetained]

lemma isSiteVertexRetained_succ_castSucc {W L : ℕ} (cfg : SiteConfig W L) (k : Fin L) (i : Fin W) :
    isSiteVertexRetained cfg (i, k.succ.castSucc) = cfg k i := by
  simp [isSiteVertexRetained]

lemma isSiteVertexRetained_castSucc_succ {W L : ℕ} (cfg : SiteConfig W L) (k : Fin L) (j : Fin W) :
    isSiteVertexRetained cfg (j, k.castSucc.succ) = cfg k j := by
  simp [isSiteVertexRetained]

/-- Subdigraph of `rectLayeredDigraph W L` induced by the retained vertex set $V \setminus U'$ in
site percolation, retaining precisely the directed edges of
$H$ whose endpoints both lie in $V \setminus U'$. -/
def siteInducedDigraph {W L : ℕ} (cfg : SiteConfig W L) : Digraph (RectVertex W L) where
  Adj u v :=
    (rectLayeredDigraph W L).Adj u v ∧
      isSiteVertexRetained cfg u = true ∧ isSiteVertexRetained cfg v = true

@[simp]
lemma siteInducedDigraph_adj {W L : ℕ} (cfg : SiteConfig W L) (u v : RectVertex W L) :
    (siteInducedDigraph cfg).Adj u v ↔
      (rectLayeredDigraph W L).Adj u v ∧
        isSiteVertexRetained cfg u = true ∧ isSiteVertexRetained cfg v = true := by
  rfl

/-- Single-layer edge probability weight $\prod_{i, j \in [W]} (1 - p)^{\mathbf{1}_{e_{ij}}}
p^{1 - \mathbf{1}_{e_{ij}}}$ for bond percolation with removal probability $p$. -/
def bondLayerProbWeight (p : ℝ) (W : ℕ) (layer : Fin W → Fin W → Bool) : ℝ :=
  ∏ i : Fin W, ∏ j : Fin W, if layer i j then (1 - p) else p

lemma bondLayerProbWeight_def (p : ℝ) (W : ℕ) (layer : Fin W → Fin W → Bool) :
    bondLayerProbWeight p W layer =
      ∏ i : Fin W, ∏ j : Fin W, if layer i j then (1 - p) else p := by
  rfl

/-- Probability weight $\mathbb{P}(G = \mathrm{cfg})$ of a bond percolation configuration under
$G^{\mathrm{bond}}(p, W, L)$, where each directed edge is
deleted independently with probability $p$ and retained with probability $1 - p$. -/
def bondProbWeight (p : ℝ) (W L : ℕ) (cfg : BondConfig W L) : ℝ :=
  ∏ ℓ : Fin (L + 1), bondLayerProbWeight p W (cfg ℓ)

lemma bondProbWeight_def (p : ℝ) (W L : ℕ) (cfg : BondConfig W L) :
    bondProbWeight p W L cfg = ∏ ℓ : Fin (L + 1), bondLayerProbWeight p W (cfg ℓ) := by
  rfl

/-- Single-layer vertex probability weight $\prod_{i \in [W]} (1 - p)^{\mathbf{1}_{v_i}}
p^{1 - \mathbf{1}_{v_i}}$ for site percolation with removal probability $p$. -/
def siteLayerProbWeight (p : ℝ) (W : ℕ) (layer : Fin W → Bool) : ℝ :=
  ∏ i : Fin W, if layer i then (1 - p) else p

lemma siteLayerProbWeight_def (p : ℝ) (W : ℕ) (layer : Fin W → Bool) :
    siteLayerProbWeight p W layer = ∏ i : Fin W, if layer i then (1 - p) else p := by
  rfl

/-- Probability weight $\mathbb{P}(G = \mathrm{cfg})$ of a site percolation configuration under
$G^{\mathrm{site}}(p, W, L)$, where each hidden-layer vertex
is removed independently with probability $p$ and retained with probability $1 - p$. -/
def siteProbWeight (p : ℝ) (W L : ℕ) (cfg : SiteConfig W L) : ℝ :=
  ∏ ℓ : Fin L, siteLayerProbWeight p W (cfg ℓ)

lemma siteProbWeight_def (p : ℝ) (W L : ℕ) (cfg : SiteConfig W L) :
    siteProbWeight p W L cfg = ∏ ℓ : Fin L, siteLayerProbWeight p W (cfg ℓ) := by
  rfl

lemma bondLayerProbWeight_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W : ℕ)
    (layer : Fin W → Fin W → Bool) :
    0 ≤ bondLayerProbWeight p W layer := by
  rw [bondLayerProbWeight_def]
  refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs <;> linarith

lemma bondProbWeight_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (cfg : BondConfig W L) :
    0 ≤ bondProbWeight p W L cfg := by
  rw [bondProbWeight_def]
  exact Finset.prod_nonneg fun ℓ _ ↦ bondLayerProbWeight_nonneg hp₀ hp₁ W (cfg ℓ)

lemma siteLayerProbWeight_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W : ℕ)
    (layer : Fin W → Bool) :
    0 ≤ siteLayerProbWeight p W layer := by
  rw [siteLayerProbWeight_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs <;> linarith

lemma siteProbWeight_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (cfg : SiteConfig W L) :
    0 ≤ siteProbWeight p W L cfg := by
  rw [siteProbWeight_def]
  exact Finset.prod_nonneg fun ℓ _ ↦ siteLayerProbWeight_nonneg hp₀ hp₁ W (cfg ℓ)

@[simp]
lemma sum_siteLayerProbWeight (p : ℝ) (W : ℕ) :
    ∑ layer : Fin W → Bool, siteLayerProbWeight p W layer = 1 := by
  simp only [siteLayerProbWeight_def]
  have h := (Fintype.prod_sum (fun (_ : Fin W) (b : Bool) ↦ if b then (1 - p) else p)).symm
  rw [h]
  simp

@[simp]
lemma sum_siteProbWeight (p : ℝ) (W L : ℕ) :
    ∑ cfg : SiteConfig W L, siteProbWeight p W L cfg = 1 := by
  simp only [siteProbWeight_def]
  rw [← Fintype.prod_sum]
  simp

@[simp]
lemma sum_bondLayerProbWeight (p : ℝ) (W : ℕ) :
    ∑ layer : Fin W → Fin W → Bool, bondLayerProbWeight p W layer = 1 := by
  have hEq : ∀ layer : Fin W → Fin W → Bool,
      bondLayerProbWeight p W layer = ∏ i : Fin W, siteLayerProbWeight p W (layer i) := by
    intro layer
    simp [bondLayerProbWeight_def, siteLayerProbWeight_def]
  simp_rw [hEq, ← Fintype.prod_sum]
  simp

@[simp]
lemma sum_bondProbWeight (p : ℝ) (W L : ℕ) :
    ∑ cfg : BondConfig W L, bondProbWeight p W L cfg = 1 := by
  simp only [bondProbWeight_def]
  rw [← Fintype.prod_sum]
  simp

/-- Set of vertices in layer $\ell + 1$ reachable from a subset $S \subseteq [W]$ of layer $\ell$
across a single directed edge layer `layer : Fin W → Fin W → Bool`. -/
def bondStepReachable {W : ℕ} (S : Finset (Fin W)) (layer : Fin W → Fin W → Bool) :
    Finset (Fin W) :=
  Finset.univ.filter fun j ↦ ∃ i ∈ S, layer i j = true

lemma bondStepReachable_def {W : ℕ} (S : Finset (Fin W)) (layer : Fin W → Fin W → Bool) :
    bondStepReachable S layer = Finset.univ.filter fun j ↦ ∃ i ∈ S, layer i j = true := by
  rfl

@[simp]
lemma mem_bondStepReachable {W : ℕ} (S : Finset (Fin W)) (layer : Fin W → Fin W → Bool)
    (j : Fin W) :
    j ∈ bondStepReachable S layer ↔ ∃ i ∈ S, layer i j = true := by
  simp [bondStepReachable]

@[simp]
lemma bondStepReachable_empty {W : ℕ} (layer : Fin W → Fin W → Bool) :
    bondStepReachable (∅ : Finset (Fin W)) layer = ∅ := by
  ext j
  simp

lemma bondStepReachable_mono_set {W : ℕ} {S₁ S₂ : Finset (Fin W)} (hS : S₁ ⊆ S₂)
    (layer : Fin W → Fin W → Bool) :
    bondStepReachable S₁ layer ⊆ bondStepReachable S₂ layer := by
  intro j hj
  rw [mem_bondStepReachable] at hj ⊢
  rcases hj with ⟨i, hi, hEdge⟩
  exact ⟨i, hS hi, hEdge⟩

lemma bondStepReachable_mono_layer {W : ℕ} (S : Finset (Fin W))
    {layer₁ layer₂ : Fin W → Fin W → Bool}
    (hL : ∀ i j, layer₁ i j = true → layer₂ i j = true) :
    bondStepReachable S layer₁ ⊆ bondStepReachable S layer₂ := by
  intro j hj
  rw [mem_bondStepReachable] at hj ⊢
  rcases hj with ⟨i, hi, hEdge⟩
  exact ⟨i, hi, hL i j hEdge⟩

/-- Set $\mathcal{C}_\ell(G)$ of vertices in layer $\ell \in \{0, \dots, L + 1\}$ reachable by a
directed path from the input layer $\ell = 0$ in a bond percolation configuration `cfg`. -/
def bondReachableAt {W L : ℕ} (cfg : BondConfig W L) : Fin (L + 2) → Finset (Fin W) :=
  Fin.induction
    Finset.univ
    (fun ℓ prev ↦ bondStepReachable prev (cfg ℓ))

@[simp]
lemma bondReachableAt_zero {W L : ℕ} (cfg : BondConfig W L) :
    bondReachableAt cfg 0 = Finset.univ := by
  unfold bondReachableAt
  exact Fin.induction_zero _ _

@[simp]
lemma bondReachableAt_succ {W L : ℕ} (cfg : BondConfig W L) (ℓ : Fin (L + 1)) :
    bondReachableAt cfg ℓ.succ = bondStepReachable (bondReachableAt cfg ℓ.castSucc) (cfg ℓ) := by
  unfold bondReachableAt
  exact Fin.induction_succ _ _ ℓ

/-- Set $\mathcal{C}(G) = \mathcal{C}_{L + 1}(G)$ of output-layer vertices reachable from the input
layer in a bond percolation configuration. -/
def bondConnectedOutputs {W L : ℕ} (cfg : BondConfig W L) : Finset (Fin W) :=
  bondReachableAt cfg (Fin.last (L + 1))

lemma bondConnectedOutputs_def {W L : ℕ} (cfg : BondConfig W L) :
    bondConnectedOutputs cfg = bondReachableAt cfg (Fin.last (L + 1)) := by
  rfl

/-- `bondReachableAt cfg ℓ` coincides identically with directed-walk reachability from the input
layer $\ell = 0$ in `bondSubdigraph cfg`. -/
theorem mem_bondReachableAt_iff_reflTransGen {W L : ℕ} (cfg : BondConfig W L) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin W),
      j ∈ bondReachableAt cfg ℓ ↔
        ∃ i₀ : Fin W, Relation.ReflTransGen (bondSubdigraph cfg).Adj (i₀, 0) (j, ℓ) := by
  refine Fin.induction ?_ ?_
  · intro j
    simp only [bondReachableAt_zero, Finset.mem_univ, true_iff]
    exact ⟨j, Relation.ReflTransGen.refl⟩
  · intro ℓ ih j
    rw [bondReachableAt_succ, mem_bondStepReachable]
    constructor
    · rintro ⟨i, hi, hEdge⟩
      rcases (ih i).mp hi with ⟨i₀, hWalk⟩
      exact ⟨i₀, hWalk.tail ⟨ℓ, i, j, rfl, rfl, hEdge⟩⟩
    · rintro ⟨i₀, hWalk⟩
      rcases hWalk.cases_tail with hEq | ⟨u, hPrev, hEdge⟩
      · have hSnd : ℓ.succ = 0 := (Prod.ext_iff.mp hEq).2
        exact False.elim (Fin.succ_ne_zero ℓ hSnd)
      · rcases hEdge with ⟨ℓ', i', j', rfl, hTarget, hEdge⟩
        have hSnd : ℓ'.succ = ℓ.succ := (Prod.ext_iff.mp hTarget.symm).2
        have hℓ : ℓ' = ℓ := Fin.succ_inj.mp hSnd
        subst hℓ
        have hj : j' = j := (Prod.ext_iff.mp hTarget.symm).1
        subst hj
        exact ⟨i', (ih i').mpr ⟨i₀, hPrev⟩, hEdge⟩

/-- `bondConnectedOutputs cfg` coincides identically with output vertices reachable by a directed
walk from the input layer in `bondSubdigraph cfg`. -/
theorem mem_bondConnectedOutputs_iff_reflTransGen {W L : ℕ} (cfg : BondConfig W L) (j : Fin W) :
    j ∈ bondConnectedOutputs cfg ↔
      ∃ i₀ : Fin W,
        Relation.ReflTransGen (bondSubdigraph cfg).Adj (i₀, 0) (j, Fin.last (L + 1)) := by
  rw [bondConnectedOutputs_def]
  exact mem_bondReachableAt_iff_reflTransGen cfg (Fin.last (L + 1)) j

/-- Set of vertices in hidden layer $\ell + 1$ reachable from a subset $S \subseteq [W]$ of layer
$\ell$ in the site percolation model when the retained vertices in layer $\ell + 1$ are given by
`layer : Fin W → Bool`. -/
def siteStepReachable {W : ℕ} (S : Finset (Fin W)) (layer : Fin W → Bool) :
    Finset (Fin W) :=
  if S.Nonempty then Finset.univ.filter fun j ↦ layer j = true else ∅

lemma siteStepReachable_def {W : ℕ} (S : Finset (Fin W)) (layer : Fin W → Bool) :
    siteStepReachable S layer =
      if S.Nonempty then Finset.univ.filter fun j ↦ layer j = true else ∅ := by
  rfl

/-- Set $\mathcal{C}_\ell(G)$ of vertices in hidden layer $\ell \in \{0, \dots, L\}$ reachable from
the input layer $\ell = 0$ in a site percolation configuration `cfg`. -/
def siteHiddenReachableAt {W L : ℕ} (cfg : SiteConfig W L) : Fin (L + 1) → Finset (Fin W) :=
  Fin.induction
    Finset.univ
    (fun ℓ prev ↦ siteStepReachable prev (cfg ℓ))

@[simp]
lemma siteHiddenReachableAt_zero {W L : ℕ} (cfg : SiteConfig W L) :
    siteHiddenReachableAt cfg 0 = Finset.univ := by
  unfold siteHiddenReachableAt
  exact Fin.induction_zero _ _

@[simp]
lemma siteHiddenReachableAt_succ {W L : ℕ} (cfg : SiteConfig W L) (ℓ : Fin L) :
    siteHiddenReachableAt cfg ℓ.succ =
      siteStepReachable (siteHiddenReachableAt cfg ℓ.castSucc) (cfg ℓ) := by
  unfold siteHiddenReachableAt
  exact Fin.induction_succ _ _ ℓ

/-- Set $\mathcal{C}(G)$ of output-layer vertices (in layer $L + 1$, where no vertices are removed)
connected by a directed path to the input layer in a site percolation configuration. -/
def siteConnectedOutputs {W L : ℕ} (cfg : SiteConfig W L) : Finset (Fin W) :=
  if (siteHiddenReachableAt cfg (Fin.last L)).Nonempty then Finset.univ else ∅

lemma siteConnectedOutputs_def {W L : ℕ} (cfg : SiteConfig W L) :
    siteConnectedOutputs cfg =
      if (siteHiddenReachableAt cfg (Fin.last L)).Nonempty then Finset.univ else ∅ := by
  rfl

/-- Embedding of a `BondConfig W L` as a $\{0, 1\}$-valued dropconnect filter parameter vector
`NetworkParams (constWidthArch L W σ)` of a constant-width feedforward neural network
(`background.tex` lines 151–153, 242–259). -/
def bondFilterParams {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ} (cfg : BondConfig W L) :
    NetworkParams (constWidthArch L W σ) :=
  fun ℓ ↦
    { weight := fun j i ↦ if cfg ℓ i j then 1 else 0
      bias := fun _ ↦ 1 }

lemma bondFilterParams_def {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ} (cfg : BondConfig W L) :
    bondFilterParams (σ := σ) cfg =
      fun ℓ ↦
        { weight := fun j i ↦ if cfg ℓ i j then 1 else 0
          bias := fun _ ↦ 1 } := by
  rfl

@[simp]
lemma bondFilterParams_weight {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ} (cfg : BondConfig W L)
    (ℓ : Fin (L + 1)) (j i : Fin W) :
    (bondFilterParams (σ := σ) cfg ℓ).weight j i = if cfg ℓ i j then 1 else 0 := by
  rfl

@[simp]
lemma bondFilterParams_bias {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ} (cfg : BondConfig W L)
    (ℓ : Fin (L + 1)) (j : Fin W) :
    (bondFilterParams (σ := σ) cfg ℓ).bias j = 1 := by
  rfl

/-- Canonical embedding of a site percolation configuration `SiteConfig W L` into `BondConfig W L`,
retaining directed edge $(i, \ell) \to (j, \ell + 1)$ if and only if both endpoint vertices
$(i, \ell)$ and $(j, \ell + 1)$ are retained under `isSiteVertexRetained cfg`
(`\label{def:rect_layered_perc}`, `background.tex` lines 151–153, 242–259). -/
def siteToBondConfig {W L : ℕ} (cfg : SiteConfig W L) : BondConfig W L :=
  fun ℓ i j ↦
    isSiteVertexRetained cfg (i, ℓ.castSucc) && isSiteVertexRetained cfg (j, ℓ.succ)

lemma siteToBondConfig_def {W L : ℕ} (cfg : SiteConfig W L) :
    siteToBondConfig cfg = fun ℓ i j ↦
      isSiteVertexRetained cfg (i, ℓ.castSucc) && isSiteVertexRetained cfg (j, ℓ.succ) := by
  rfl

/-- Embedding of a `SiteConfig W L` as a $\{0, 1\}$-valued original-dropout filter parameter vector
on a constant-width feedforward neural network (`background.tex` lines 151–153, 242–259): every
dropped hidden neuron has all incoming and outgoing weights set to $0$, while input/output
neurons and biases remain unfiltered. -/
def siteFilterParams {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ} (cfg : SiteConfig W L) :
    NetworkParams (constWidthArch L W σ) :=
  bondFilterParams (siteToBondConfig cfg)

lemma siteFilterParams_def {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ} (cfg : SiteConfig W L) :
    siteFilterParams (σ := σ) cfg = bondFilterParams (siteToBondConfig cfg) := by
  rfl

/-- Every incoming weight into a dropped hidden neuron $(j, k + 1)$ (`cfg k j = false`) vanishes
in `siteFilterParams cfg` (`background.tex` lines 151–153). -/
lemma siteFilterParams_weight_eq_zero_of_hidden_dropped_incoming {L W : ℕ}
    {σ : Fin (L + 1) → ℝ → ℝ} (cfg : SiteConfig W L) (k : Fin L) (j i : Fin W)
    (hDrop : cfg k j = false) :
    (siteFilterParams (σ := σ) cfg k.castSucc).weight j i = 0 := by
  have hFalse : siteToBondConfig cfg k.castSucc i j = false := by
    rw [siteToBondConfig_def]
    dsimp only
    rw [isSiteVertexRetained_castSucc_succ cfg k j, hDrop, Bool.and_false]
  rw [siteFilterParams_def, bondFilterParams_weight, hFalse]
  rfl

/-- Every outgoing weight from a dropped hidden neuron $(i, k + 1)$ (`cfg k i = false`) vanishes
in `siteFilterParams cfg` (`background.tex` lines 151–153). -/
lemma siteFilterParams_weight_eq_zero_of_hidden_dropped_outgoing {L W : ℕ}
    {σ : Fin (L + 1) → ℝ → ℝ} (cfg : SiteConfig W L) (k : Fin L) (i j : Fin W)
    (hDrop : cfg k i = false) :
    (siteFilterParams (σ := σ) cfg k.succ).weight j i = 0 := by
  have hFalse : siteToBondConfig cfg k.succ i j = false := by
    rw [siteToBondConfig_def]
    dsimp only
    rw [isSiteVertexRetained_succ_castSucc cfg k i, hDrop, Bool.false_and]
  rw [siteFilterParams_def, bondFilterParams_weight, hFalse]
  rfl

lemma isBinaryFilter_bondFilterParams {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ}
    (cfg : BondConfig W L) :
    IsBinaryFilter (bondFilterParams (σ := σ) cfg) := by
  rw [isBinaryFilter_iff]
  constructor
  · intro ℓ j i
    rw [bondFilterParams_weight]
    split_ifs <;> simp
  · intro ℓ j
    right
    exact bondFilterParams_bias cfg ℓ j

lemma isBinaryFilter_siteFilterParams {L W : ℕ} {σ : Fin (L + 1) → ℝ → ℝ}
    (cfg : SiteConfig W L) :
    IsBinaryFilter (siteFilterParams (σ := σ) cfg) :=
  isBinaryFilter_bondFilterParams (siteToBondConfig cfg)

lemma measurable_bondFilterParams {L W : ℕ} (σ : Fin (L + 1) → ℝ → ℝ) :
    Measurable (bondFilterParams (L := L) (W := W) (σ := σ)) :=
  Measurable.of_discrete

lemma measurable_siteFilterParams {L W : ℕ} (σ : Fin (L + 1) → ℝ → ℝ) :
    Measurable (siteFilterParams (L := L) (W := W) (σ := σ)) :=
  Measurable.of_discrete

/-- The neural-network connectivity graph of `bondFilterParams cfg` has the exact same reachable
sets at every layer $\ell \in \{0, \dots, L + 1\}$ as the bond percolation configuration `cfg`. -/
lemma mem_bondReachableAt_iff_isReachableAt_bondFilterParams {L W : ℕ}
    (σ : Fin (L + 1) → ℝ → ℝ) (cfg : BondConfig W L) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin W),
      j ∈ bondReachableAt cfg ℓ ↔
        IsReachableAt (constWidthArch L W σ) (bondFilterParams (σ := σ) cfg) ℓ j := by
  refine Fin.induction ?_ ?_
  · intro j
    simp only [bondReachableAt_zero, Finset.mem_univ, true_iff]
    exact isReachableAt_zero _ _ _
  · intro ℓ ih j
    simp only [bondReachableAt_succ, mem_bondStepReachable]
    rw [isReachableAt_succ]
    change (∃ i ∈ bondReachableAt cfg ℓ.castSucc, cfg ℓ i j = true) ↔
      ∃ i : Fin W,
        IsReachableAt (constWidthArch L W σ) (bondFilterParams (σ := σ) cfg) ℓ.castSucc i ∧
          (bondFilterParams (σ := σ) cfg ℓ).weight j i ≠ 0
    refine ⟨fun ⟨i, hi, hEdge⟩ ↦ ⟨i, (ih i).mp hi, ?_⟩,
      fun ⟨i, hi, hne⟩ ↦ ⟨i, (ih i).mpr hi, ?_⟩⟩
    · rw [bondFilterParams_weight, hEdge]
      exact one_ne_zero
    · rw [bondFilterParams_weight] at hne
      by_contra hFalse
      have hEq : cfg ℓ i j = false := Bool.eq_false_iff.mpr hFalse
      rw [hEq] at hne
      exact hne rfl

/-- The output reachable set $\mathcal{C}(G(F(\cdot, f)))$ of a dropconnect-filtered network
coincides identically with `bondConnectedOutputs cfg` (`background.tex` lines 242–259). -/
@[simp]
lemma connectedOutputs_bondFilterParams {L W : ℕ} (σ : Fin (L + 1) → ℝ → ℝ)
    (cfg : BondConfig W L) :
    connectedOutputs (constWidthArch L W σ) (bondFilterParams (σ := σ) cfg) =
      bondConnectedOutputs cfg := by
  ext j
  rw [mem_connectedOutputs, bondConnectedOutputs_def]
  exact (mem_bondReachableAt_iff_isReachableAt_bondFilterParams σ cfg (Fin.last (L + 1)) j).symm

/-- Under `siteToBondConfig`, `bondSubdigraph (siteToBondConfig cfg)` coincides edge-for-edge with
the vertex-induced subdigraph `siteInducedDigraph cfg`. -/
@[simp]
theorem bondSubdigraph_siteToBondConfig {W L : ℕ} (cfg : SiteConfig W L) :
    bondSubdigraph (siteToBondConfig cfg) = siteInducedDigraph cfg := by
  ext u v
  simp only [bondSubdigraph_adj, siteInducedDigraph_adj, rectLayeredDigraph_adj,
    siteToBondConfig_def, Bool.and_eq_true]
  constructor
  · rintro ⟨ℓ, i, j, rfl, rfl, hU, hV⟩
    exact ⟨⟨ℓ, i, j, rfl, rfl⟩, hU, hV⟩
  · rintro ⟨⟨ℓ, i, j, rfl, rfl⟩, hU, hV⟩
    exact ⟨ℓ, i, j, rfl, rfl, hU, hV⟩

/-- Directed edges of the neural-network connectivity graph
$G(F(\cdot, \mathrm{siteFilterParams}(\mathrm{cfg})))$ coincide edge-for-edge with those of
the vertex-induced site percolation digraph `siteInducedDigraph cfg`
(`background.tex` lines 242–259). -/
theorem connectivityDigraph_siteFilterParams_adj_iff {L W : ℕ} (σ : Fin (L + 1) → ℝ → ℝ)
    (cfg : SiteConfig W L) (u v : RectVertex W L) :
    (connectivityDigraph (constWidthArch L W σ) (siteFilterParams (σ := σ) cfg)).Adj
        ⟨u.2, u.1⟩ ⟨v.2, v.1⟩ ↔
      (siteInducedDigraph cfg).Adj u v := by
  rw [← bondSubdigraph_siteToBondConfig, siteFilterParams_def, connectivityDigraph_adj,
    bondSubdigraph_adj]
  rcases u with ⟨iu, ℓu⟩
  rcases v with ⟨jv, ℓv⟩
  constructor
  · rintro ⟨ℓ, i, j, hU, hV, hW⟩
    have hℓu : ℓu = ℓ.castSucc := congrArg Sigma.fst hU
    have hℓv : ℓv = ℓ.succ := congrArg Sigma.fst hV
    subst hℓu hℓv
    have hi : iu = i := eq_of_heq (Sigma.ext_iff.mp hU).2
    have hj : jv = j := eq_of_heq (Sigma.ext_iff.mp hV).2
    subst hi hj
    rw [bondFilterParams_weight] at hW
    have hEdge : siteToBondConfig cfg ℓ iu jv = true := by
      by_contra hFalse
      have hEq : siteToBondConfig cfg ℓ iu jv = false := Bool.eq_false_iff.mpr hFalse
      rw [hEq] at hW
      exact hW rfl
    exact ⟨ℓ, iu, jv, rfl, rfl, hEdge⟩
  · rintro ⟨ℓ, i, j, hU, hV, hEdge⟩
    rw [Prod.mk.injEq] at hU hV
    rcases hU with ⟨rfl, rfl⟩
    rcases hV with ⟨rfl, rfl⟩
    refine ⟨ℓ, iu, jv, rfl, rfl, ?_⟩
    rw [bondFilterParams_weight, hEdge]
    exact one_ne_zero

private lemma bondReachableAt_siteToBondConfig_castSucc_aux {W L : ℕ} (cfg : SiteConfig W L) :
    ∀ ℓ : Fin (L + 1),
      bondReachableAt (siteToBondConfig cfg) ℓ.castSucc = siteHiddenReachableAt cfg ℓ ∧
        ∀ i ∈ siteHiddenReachableAt cfg ℓ, isSiteVertexRetained cfg (i, ℓ.castSucc) = true := by
  refine Fin.induction ?_ ?_
  · refine ⟨by simp, fun i _ ↦ isSiteVertexRetained_zero cfg i⟩
  · intro ℓ ih
    have hsucc : ℓ.succ.castSucc = ℓ.castSucc.succ := rfl
    have hReach :
        bondReachableAt (siteToBondConfig cfg) ℓ.succ.castSucc =
          siteHiddenReachableAt cfg ℓ.succ := by
      rw [hsucc, bondReachableAt_succ, ih.1, siteHiddenReachableAt_succ]
      ext j
      simp only [mem_bondStepReachable, siteStepReachable_def, siteToBondConfig_def,
        Bool.and_eq_true, isSiteVertexRetained_castSucc_succ]
      split_ifs with hNon
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, _, _, hj⟩
          exact hj
        · intro hj
          rcases hNon with ⟨i, hi⟩
          exact ⟨i, hi, ih.2 i hi, hj⟩
      · simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
        intro i hi _ _
        exact hNon ⟨i, hi⟩
    refine ⟨hReach, fun j hj ↦ ?_⟩
    rw [siteHiddenReachableAt_succ, siteStepReachable_def] at hj
    split_ifs at hj with hNon
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hsucc, isSiteVertexRetained_castSucc_succ, hj]
    · exact False.elim ((Finset.notMem_empty j) hj)

lemma bondReachableAt_siteToBondConfig_castSucc {W L : ℕ} (cfg : SiteConfig W L) :
    ∀ ℓ : Fin (L + 1),
      bondReachableAt (siteToBondConfig cfg) ℓ.castSucc = siteHiddenReachableAt cfg ℓ :=
  fun ℓ ↦ (bondReachableAt_siteToBondConfig_castSucc_aux cfg ℓ).1

@[simp]
lemma bondConnectedOutputs_siteToBondConfig {W L : ℕ} (cfg : SiteConfig W L) :
    bondConnectedOutputs (siteToBondConfig cfg) = siteConnectedOutputs cfg := by
  rw [bondConnectedOutputs_def]
  have hLast : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := rfl
  have hAux := bondReachableAt_siteToBondConfig_castSucc_aux cfg (Fin.last L)
  rw [hLast, bondReachableAt_succ, hAux.1]
  ext j
  simp only [mem_bondStepReachable, siteConnectedOutputs_def, siteToBondConfig_def,
    Bool.and_eq_true]
  split_ifs with hNon
  · simp only [Finset.mem_univ, iff_true]
    rcases hNon with ⟨i, hi⟩
    exact ⟨i, hi, hAux.2 i hi, isSiteVertexRetained_last cfg j⟩
  · simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro i hi _ _
    exact hNon ⟨i, hi⟩

/-- `siteConnectedOutputs cfg` coincides identically with output vertices reachable by a directed
walk from the input layer in the vertex-induced subdigraph `siteInducedDigraph cfg`. -/
theorem mem_siteConnectedOutputs_iff_reflTransGen {W L : ℕ} (cfg : SiteConfig W L) (j : Fin W) :
    j ∈ siteConnectedOutputs cfg ↔
      ∃ i₀ : Fin W,
        Relation.ReflTransGen (siteInducedDigraph cfg).Adj (i₀, 0) (j, Fin.last (L + 1)) := by
  rw [← bondConnectedOutputs_siteToBondConfig, mem_bondConnectedOutputs_iff_reflTransGen,
    bondSubdigraph_siteToBondConfig]

/-- The output reachable set $\mathcal{C}(G(F(\cdot, f)))$ of an original-dropout-filtered network
coincides identically with `siteConnectedOutputs cfg` (`background.tex` lines 242–259). -/
@[simp]
lemma connectedOutputs_siteFilterParams {L W : ℕ} (σ : Fin (L + 1) → ℝ → ℝ)
    (cfg : SiteConfig W L) :
    connectedOutputs (constWidthArch L W σ) (siteFilterParams (σ := σ) cfg) =
      siteConnectedOutputs cfg := by
  rw [siteFilterParams_def, connectedOutputs_bondFilterParams,
    bondConnectedOutputs_siteToBondConfig]

/-- For $0 < W$, a hidden layer $\ell \in \{0, \dots, L\}$ in the site percolation model has a
nonempty reachable set if and only if every preceding hidden layer $k < \ell$ contains at least one
retained vertex. -/
lemma siteHiddenReachableAt_nonempty_iff {W L : ℕ} (hW : 0 < W) (cfg : SiteConfig W L) :
    ∀ ℓ : Fin (L + 1),
      (siteHiddenReachableAt cfg ℓ).Nonempty ↔
        ∀ (k : Fin L), k.val < ℓ.val → ∃ i : Fin W, cfg k i = true := by
  have : Nonempty (Fin W) := Fin.pos_iff_nonempty.mp hW
  refine Fin.induction ?_ ?_
  · simp
  · intro ℓ ih
    rw [siteHiddenReachableAt_succ, siteStepReachable_def]
    split_ifs with hPrev
    · have hPrev' := ih.mp hPrev
      simp only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and, Fin.val_succ]
      refine ⟨fun ⟨i, hi⟩ k hk ↦ ?_, fun h ↦ h ℓ (Nat.lt_succ_self _)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact hPrev' k hlt
      · have hkℓ : k = ℓ := Fin.ext heq
        subst hkℓ
        exact ⟨i, hi⟩
    · refine ⟨fun hEmpty ↦ (Finset.not_nonempty_empty hEmpty).elim,
        fun hAll ↦ False.elim (hPrev ?_)⟩
      exact ih.mpr fun k hk ↦ hAll k (Nat.lt_succ_of_lt hk)

/-- For $0 < W$, the output reachable set $\mathcal{C}(G)$ in site percolation is nonempty if and
only if every hidden layer has at least one retained vertex. -/
lemma siteConnectedOutputs_nonempty_iff {W L : ℕ} (hW : 0 < W) (cfg : SiteConfig W L) :
    (siteConnectedOutputs cfg).Nonempty ↔
      ∀ ℓ : Fin L, ∃ i : Fin W, cfg ℓ i = true := by
  have : Nonempty (Fin W) := Fin.pos_iff_nonempty.mp hW
  rw [siteConnectedOutputs_def]
  split_ifs with h
  · simp only [Finset.univ_nonempty, true_iff]
    intro ℓ
    exact (siteHiddenReachableAt_nonempty_iff hW cfg (Fin.last L)).mp h ℓ ℓ.isLt
  · refine ⟨fun hEmpty ↦ (Finset.not_nonempty_empty hEmpty).elim,
      fun hAll ↦ False.elim (h ?_)⟩
    exact (siteHiddenReachableAt_nonempty_iff hW cfg (Fin.last L)).mpr fun k _ ↦ hAll k

/-- Bond percolation function $\theta^{\mathrm{bond}}(p, W, L) := \mathbb{P}(\lvert \mathcal{C}(G)
\rvert > 0)$ for $G \sim G^{\mathrm{bond}}(p, W, L)$. -/
def thetaBond (p : ℝ) (W L : ℕ) : ℝ :=
  ∑ cfg : BondConfig W L,
    if (bondConnectedOutputs cfg).Nonempty then bondProbWeight p W L cfg else 0

/-- Site percolation function $\theta^{\mathrm{site}}(p, W, L) := \mathbb{P}(\lvert \mathcal{C}(G)
\rvert > 0)$ for $G \sim G^{\mathrm{site}}(p, W, L)$. -/
def thetaSite (p : ℝ) (W L : ℕ) : ℝ :=
  ∑ cfg : SiteConfig W L,
    if (siteConnectedOutputs cfg).Nonempty then siteProbWeight p W L cfg else 0

lemma thetaBond_def (p : ℝ) (W L : ℕ) :
    thetaBond p W L =
      ∑ cfg : BondConfig W L,
        if (bondConnectedOutputs cfg).Nonempty then bondProbWeight p W L cfg else 0 := by
  rfl

lemma thetaSite_def (p : ℝ) (W L : ℕ) :
    thetaSite p W L =
      ∑ cfg : SiteConfig W L,
        if (siteConnectedOutputs cfg).Nonempty then siteProbWeight p W L cfg else 0 := by
  rfl

lemma thetaBond_zero_depth_eq (p : ℝ) (W : ℕ) :
    thetaBond p W 0 =
      ∑ layer : Fin W → Fin W → Bool,
        if (bondStepReachable Finset.univ layer).Nonempty then
          bondLayerProbWeight p W layer
        else 0 := by
  rw [thetaBond_def, ← Fintype.sum_equiv (bondConfigZeroEquiv W) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun layer _ ↦ ?_
  have hConn :
      bondConnectedOutputs (bondConfigZeroEquiv W layer) =
        bondStepReachable Finset.univ layer := by
    rw [bondConnectedOutputs_def]
    change bondReachableAt (bondConfigZeroEquiv W layer) (0 : Fin 1).succ = _
    have hCS : (0 : Fin 1).castSucc = 0 := rfl
    rw [bondReachableAt_succ, hCS, bondReachableAt_zero, bondConfigZeroEquiv_apply]
  have hProb :
      bondProbWeight p W 0 (bondConfigZeroEquiv W layer) = bondLayerProbWeight p W layer := by
    simp [bondProbWeight_def]
  rw [hConn, hProb]

lemma thetaBond_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    0 ≤ thetaBond p W L := by
  rw [thetaBond_def]
  refine Finset.sum_nonneg fun cfg _ ↦ ?_
  split_ifs
  · exact bondProbWeight_nonneg hp₀ hp₁ W L cfg
  · exact le_rfl

lemma thetaBond_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    thetaBond p W L ≤ 1 := by
  rw [thetaBond_def]
  refine (Finset.sum_le_sum fun cfg _ ↦ ?_).trans (sum_bondProbWeight p W L).le
  split_ifs
  · exact le_rfl
  · exact bondProbWeight_nonneg hp₀ hp₁ W L cfg

lemma thetaSite_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    0 ≤ thetaSite p W L := by
  rw [thetaSite_def]
  refine Finset.sum_nonneg fun cfg _ ↦ ?_
  split_ifs
  · exact siteProbWeight_nonneg hp₀ hp₁ W L cfg
  · exact le_rfl

lemma thetaSite_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    thetaSite p W L ≤ 1 := by
  rw [thetaSite_def]
  refine (Finset.sum_le_sum fun cfg _ ↦ ?_).trans (sum_siteProbWeight p W L).le
  split_ifs
  · exact le_rfl
  · exact siteProbWeight_nonneg hp₀ hp₁ W L cfg

/-! ### Discrete Laws (`PMF`) and `HasLaw` Bridges for Dropconnect and Site Dropout -/

/-- Probability mass function of the bond percolation model $G^{\mathrm{bond}}(p, W, L)$. -/
noncomputable def bondPercolationPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    PMF (BondConfig W L) :=
  PMF.ofFintype (fun cfg ↦ ENNReal.ofReal (bondProbWeight p W L cfg)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun cfg _ ↦ bondProbWeight_nonneg hp₀ hp₁ W L cfg),
      sum_bondProbWeight, ENNReal.ofReal_one])

@[simp]
lemma bondPercolationPMF_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (cfg : BondConfig W L) :
    bondPercolationPMF p hp₀ hp₁ W L cfg = ENNReal.ofReal (bondProbWeight p W L cfg) := by
  unfold bondPercolationPMF
  exact PMF.ofFintype_apply _ cfg

/-- Probability mass function of the site percolation model $G^{\mathrm{site}}(p, W, L)$. -/
noncomputable def sitePercolationPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    PMF (SiteConfig W L) :=
  PMF.ofFintype (fun cfg ↦ ENNReal.ofReal (siteProbWeight p W L cfg)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun cfg _ ↦ siteProbWeight_nonneg hp₀ hp₁ W L cfg),
      sum_siteProbWeight, ENNReal.ofReal_one])

@[simp]
lemma sitePercolationPMF_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (cfg : SiteConfig W L) :
    sitePercolationPMF p hp₀ hp₁ W L cfg = ENNReal.ofReal (siteProbWeight p W L cfg) := by
  unfold sitePercolationPMF
  exact PMF.ofFintype_apply _ cfg

/-- Probability mass function of the dropconnect filter distribution on a depth-$L$, width-$W$
constant-width feedforward network (`background.tex` lines 151–153, 242–259;
`\label{cor:4:constantW}`). -/
noncomputable def dropconnectPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (σ : Fin (L + 1) → ℝ → ℝ) : PMF (NetworkParams (constWidthArch L W σ)) :=
  (bondPercolationPMF p hp₀ hp₁ W L).map (bondFilterParams (σ := σ))

lemma dropconnectPMF_def (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (σ : Fin (L + 1) → ℝ → ℝ) :
    dropconnectPMF p hp₀ hp₁ W L σ =
      (bondPercolationPMF p hp₀ hp₁ W L).map (bondFilterParams (σ := σ)) := by
  rfl

/-- Probability mass function of the original neuron-level dropout filter distribution on a
depth-$L$, width-$W$ constant-width feedforward network
(`background.tex` lines 151–153, 242–259). -/
noncomputable def siteDropoutPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (σ : Fin (L + 1) → ℝ → ℝ) : PMF (NetworkParams (constWidthArch L W σ)) :=
  (sitePercolationPMF p hp₀ hp₁ W L).map (siteFilterParams (σ := σ))

lemma siteDropoutPMF_def (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ)
    (σ : Fin (L + 1) → ℝ → ℝ) :
    siteDropoutPMF p hp₀ hp₁ W L σ =
      (sitePercolationPMF p hp₀ hp₁ W L).map (siteFilterParams (σ := σ)) := by
  rfl

lemma toMeasure_bondPercolationPMF_connected (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    (bondPercolationPMF p hp₀ hp₁ W L).toMeasure
      { cfg : BondConfig W L | (bondConnectedOutputs cfg).Nonempty } =
      ENNReal.ofReal (thetaBond p W L) := by
  rw [PMF.toMeasure_apply_eq_tsum, tsum_fintype, thetaBond_def,
    ENNReal.ofReal_sum_of_nonneg (fun cfg _ ↦ by
      split_ifs
      · exact bondProbWeight_nonneg hp₀ hp₁ W L cfg
      · exact le_rfl)]
  refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  by_cases h : (bondConnectedOutputs cfg).Nonempty <;> simp [h]

lemma toMeasure_sitePercolationPMF_connected (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    (sitePercolationPMF p hp₀ hp₁ W L).toMeasure
      { cfg : SiteConfig W L | (siteConnectedOutputs cfg).Nonempty } =
      ENNReal.ofReal (thetaSite p W L) := by
  rw [PMF.toMeasure_apply_eq_tsum, tsum_fintype, thetaSite_def,
    ENNReal.ofReal_sum_of_nonneg (fun cfg _ ↦ by
      split_ifs
      · exact siteProbWeight_nonneg hp₀ hp₁ W L cfg
      · exact le_rfl)]
  refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  by_cases h : (siteConnectedOutputs cfg).Nonempty <;> simp [h]

/-- Any random filter $f$ with law `(dropconnectPMF p hp₀ hp₁ W L σ).toMeasure` is almost surely
$\{0, 1\}$-valued (`IsBinaryFilter`). -/
lemma hasLaw_dropconnectPMF_ae_isBinaryFilter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {W L : ℕ} {σ : Fin (L + 1) → ℝ → ℝ}
    {f : Ω → NetworkParams (constWidthArch L W σ)}
    (hLaw : HasLaw f (dropconnectPMF p hp₀ hp₁ W L σ).toMeasure μ) :
    ∀ᵐ ω ∂μ, IsBinaryFilter (f ω) := by
  have hs : MeasurableSet { w : NetworkParams (constWidthArch L W σ) | ¬ IsBinaryFilter w } :=
    (measurableSet_isBinaryFilter _).compl
  rw [ae_iff, hLaw.measure_eq (p := fun w ↦ ¬ IsBinaryFilter w) hs, dropconnectPMF_def,
    PMF.toMeasure_map_apply _ _ _ (measurable_bondFilterParams σ) hs]
  have hPre :
      bondFilterParams (W := W) (σ := σ) ⁻¹' { w | ¬ IsBinaryFilter w } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun cfg h ↦ h (isBinaryFilter_bondFilterParams cfg)
  rw [hPre, measure_empty]

/-- Any random filter $f$ with law `(siteDropoutPMF p hp₀ hp₁ W L σ).toMeasure` is almost surely
$\{0, 1\}$-valued (`IsBinaryFilter`). -/
lemma hasLaw_siteDropoutPMF_ae_isBinaryFilter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {W L : ℕ} {σ : Fin (L + 1) → ℝ → ℝ}
    {f : Ω → NetworkParams (constWidthArch L W σ)}
    (hLaw : HasLaw f (siteDropoutPMF p hp₀ hp₁ W L σ).toMeasure μ) :
    ∀ᵐ ω ∂μ, IsBinaryFilter (f ω) := by
  have hs : MeasurableSet { w : NetworkParams (constWidthArch L W σ) | ¬ IsBinaryFilter w } :=
    (measurableSet_isBinaryFilter _).compl
  rw [ae_iff, hLaw.measure_eq (p := fun w ↦ ¬ IsBinaryFilter w) hs, siteDropoutPMF_def,
    PMF.toMeasure_map_apply _ _ _ (measurable_siteFilterParams σ) hs]
  have hPre :
      siteFilterParams (W := W) (σ := σ) ⁻¹' { w | ¬ IsBinaryFilter w } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun cfg h ↦ h (isBinaryFilter_siteFilterParams cfg)
  rw [hPre, measure_empty]

/-- Exact probabilistic bridge between dropconnect filter realizations and bond percolation: if $f$
has law `(dropconnectPMF p hp₀ hp₁ W L σ).toMeasure`, then
$\mathbb{P}(\lvert \mathcal{C}(G(F(\cdot, f))) \rvert > 0) = \theta^{\mathrm{bond}}(p, W, L)$. -/
theorem hasLaw_dropconnectPMF_real_pathEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {W L : ℕ} {σ : Fin (L + 1) → ℝ → ℝ}
    {f : Ω → NetworkParams (constWidthArch L W σ)}
    (hLaw : HasLaw f (dropconnectPMF p hp₀ hp₁ W L σ).toMeasure μ) :
    μ.real (pathEvent (constWidthArch L W σ) f) = thetaBond p W L := by
  rw [pathEvent_def,
    hLaw.measureReal_eq (p := fun w ↦ (connectedOutputs (constWidthArch L W σ) w).Nonempty)
      (measurableSet_connectedOutputs_nonempty _),
    Measure.real_def, dropconnectPMF_def,
    PMF.toMeasure_map_apply _ _ _ (measurable_bondFilterParams σ)
      (measurableSet_connectedOutputs_nonempty _)]
  have hPre :
      bondFilterParams (σ := σ) ⁻¹'
        { w | (connectedOutputs (constWidthArch L W σ) w).Nonempty } =
        { cfg : BondConfig W L | (bondConnectedOutputs cfg).Nonempty } := by
    ext cfg
    simp
  rw [hPre, toMeasure_bondPercolationPMF_connected,
    ENNReal.toReal_ofReal (thetaBond_nonneg hp₀ hp₁ W L)]

/-- Exact probabilistic bridge between original neuron-level dropout filter realizations and site
percolation: if $f$ has law `(siteDropoutPMF p hp₀ hp₁ W L σ).toMeasure`, then
$\mathbb{P}(\lvert \mathcal{C}(G(F(\cdot, f))) \rvert > 0) = \theta^{\mathrm{site}}(p, W, L)$. -/
theorem hasLaw_siteDropoutPMF_real_pathEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {W L : ℕ} {σ : Fin (L + 1) → ℝ → ℝ}
    {f : Ω → NetworkParams (constWidthArch L W σ)}
    (hLaw : HasLaw f (siteDropoutPMF p hp₀ hp₁ W L σ).toMeasure μ) :
    μ.real (pathEvent (constWidthArch L W σ) f) = thetaSite p W L := by
  rw [pathEvent_def,
    hLaw.measureReal_eq (p := fun w ↦ (connectedOutputs (constWidthArch L W σ) w).Nonempty)
      (measurableSet_connectedOutputs_nonempty _),
    Measure.real_def, siteDropoutPMF_def,
    PMF.toMeasure_map_apply _ _ _ (measurable_siteFilterParams σ)
      (measurableSet_connectedOutputs_nonempty _)]
  have hPre :
      siteFilterParams (σ := σ) ⁻¹'
        { w | (connectedOutputs (constWidthArch L W σ) w).Nonempty } =
        { cfg : SiteConfig W L | (siteConnectedOutputs cfg).Nonempty } := by
    ext cfg
    simp
  rw [hPre, toMeasure_sitePercolationPMF_connected,
    ENNReal.toReal_ofReal (thetaSite_nonneg hp₀ hp₁ W L)]

/-! ### Critical Percolation Thresholds (Definition 2.12) -/

/-- Critical percolation threshold
$p_c := \inf \{ p \in [0, 1] : \lim_{n \to \infty} \theta_n(p) = 0 \}$
for a general percolation function $\theta$ and topology scaling sequences $W(n), L(n)$
(`background.tex:307`). -/
noncomputable def critThreshold (θ : ℝ → ℕ → ℕ → ℝ) (W L : ℕ → ℕ) : ℝ :=
  sInf { p ∈ Set.Icc (0 : ℝ) 1 | Tendsto (fun n ↦ θ p (W n) (L n)) atTop (nhds 0) }

/-- Critical percolation threshold $p_c^{\mathrm{site}}$ for the rectangular layered site
percolation model (`background.tex:307`). -/
noncomputable def siteCritThreshold (W L : ℕ → ℕ) : ℝ :=
  critThreshold thetaSite W L

/-- Critical percolation threshold $p_c^{\mathrm{bond}}$ for the rectangular layered bond
percolation model (`background.tex:307`). -/
noncomputable def bondCritThreshold (W L : ℕ → ℕ) : ℝ :=
  critThreshold thetaBond W L

lemma critThreshold_def (θ : ℝ → ℕ → ℕ → ℝ) (W L : ℕ → ℕ) :
    critThreshold θ W L =
      sInf { p ∈ Set.Icc (0 : ℝ) 1 | Tendsto (fun n ↦ θ p (W n) (L n)) atTop (nhds 0) } := by
  rfl

lemma siteCritThreshold_def (W L : ℕ → ℕ) :
    siteCritThreshold W L = critThreshold thetaSite W L := by
  rfl

lemma bondCritThreshold_def (W L : ℕ → ℕ) :
    bondCritThreshold W L = critThreshold thetaBond W L := by
  rfl

lemma bddBelow_critThreshold_set (θ : ℝ → ℕ → ℕ → ℝ) (W L : ℕ → ℕ) :
    BddBelow { p ∈ Set.Icc (0 : ℝ) 1 | Tendsto (fun n ↦ θ p (W n) (L n)) atTop (nhds 0) } :=
  ⟨0, fun _ hp ↦ hp.1.1⟩

end Papers.arxiv_2512_13853
