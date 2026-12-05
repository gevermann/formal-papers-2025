module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Liu, "Fiber Bundle Networks: A
   Geometric Machine Learning Paradigm", arXiv:2512.01151 (v1),
   https://arxiv.org/abs/2512.01151v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.FiberBundle.Constructions
public import PaperLib.Analysis.InnerProductSpace.CosineSimilarity
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Geometry.Riemannian.MatrixMetric
public import PaperLib.Statistics.Nonparametric.NearestNeighbor

/-!
# Shared Definitions for Fiber Bundle Networks (`arXiv:2512.01151v1`)

Core definitions, canonical carrier abbreviations, and unfolding lemmas shared across the
formalization of Dong Liu, *Fiber Bundle Networks: A Geometric Machine Learning Paradigm*
(`arXiv:2512.01151v1`).
-/

public section

open Bundle Set Finset
open scoped BigOperators ContDiff InnerProductSpace Matrix Manifold

namespace Papers.arxiv_2512_01151

/-! ### 1. Classification Fiber Bundle (Section 3.1, Definition 3.1) -/

/-- The trivial classification fiber bundle over category space `C` with $d$-dimensional
Euclidean feature fiber `EuclideanSpace ℝ (Fin d)` (Definition 3.1). -/
abbrev ClassificationBundle (C : Type*) (d : ℕ) : C → Type _ :=
  Bundle.Trivial C (EuclideanSpace ℝ (Fin d))

/-- Total space $\mathcal{E} = C \times \mathbb{R}^d$ of category-feature pairs. -/
abbrev TotalSpace (C : Type*) (d : ℕ) : Type _ :=
  Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) (ClassificationBundle C d)

/-- Canonical projection $\pi : \mathcal{E} \to C$ extracting the category label. -/
def bundleProj {C : Type*} {d : ℕ} (p : TotalSpace C d) : C :=
  Bundle.TotalSpace.proj p

lemma bundleProj_eq_proj {C : Type*} {d : ℕ} (p : TotalSpace C d) :
    bundleProj p = p.proj := by
  dsimp [bundleProj]

@[simp]
lemma bundleProj_mk {C : Type*} {d : ℕ} (c : C) (v : EuclideanSpace ℝ (Fin d)) :
    bundleProj (⟨c, v⟩ : TotalSpace C d) = c := by
  dsimp [bundleProj]

/-- The fiber $F_c = \{c\} \times \mathbb{R}^d$ over category $c \in C$. -/
def bundleFiber {C : Type*} {d : ℕ} (c : C) : Set (TotalSpace C d) :=
  bundleProj ⁻¹' {c}

@[simp]
lemma mem_bundleFiber_iff {C : Type*} {d : ℕ} {c : C} {p : TotalSpace C d} :
    p ∈ bundleFiber c ↔ bundleProj p = c := by
  dsimp [bundleFiber]
  exact Set.mem_singleton_iff

/-! ### 2. Wavelet Subbands and Top-$k$ Feature Extraction (Section 3.2) -/

/-- Low-frequency approximation band $[0, f_s / 2^{\ell + 1}]$ at decomposition layer $\ell$. -/
noncomputable def approxBand (f_s : ℝ) (ℓ : ℕ) : Set ℝ :=
  Set.Icc 0 (f_s / (2 : ℝ) ^ (ℓ + 1))

lemma approxBand_def (f_s : ℝ) (ℓ : ℕ) :
    approxBand f_s ℓ = Set.Icc 0 (f_s / (2 : ℝ) ^ (ℓ + 1)) := by
  dsimp [approxBand]

/-- High-frequency detail band $[f_s / 2^{\ell + 1}, f_s / 2^\ell]$ at decomposition layer
$\ell$. -/
noncomputable def detailBand (f_s : ℝ) (ℓ : ℕ) : Set ℝ :=
  Set.Icc (f_s / (2 : ℝ) ^ (ℓ + 1)) (f_s / (2 : ℝ) ^ ℓ)

lemma detailBand_def (f_s : ℝ) (ℓ : ℕ) :
    detailBand f_s ℓ = Set.Icc (f_s / (2 : ℝ) ^ (ℓ + 1)) (f_s / (2 : ℝ) ^ ℓ) := by
  dsimp [detailBand]

/-- Indices of the top-$k$ largest-energy coefficients $|c_i|^2$ in a subband coefficient
vector $c : \mathrm{Fin}\, m \to \mathbb{R}$ (Section 3.2, Equation (8)). -/
noncomputable def topKEnergyIndices {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ) : Fin k ↪ Fin m :=
  ProbabilityTheory.nearestNeighborEmbedding (hk.trans_eq (Fintype.card_fin m).symm)
    (fun i : Fin m ↦ (∑ r : Fin m, (c r) ^ 2) - (c i) ^ 2) 0

lemma topKEnergyIndices_def {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ) :
    topKEnergyIndices hk c =
      ProbabilityTheory.nearestNeighborEmbedding (hk.trans_eq (Fintype.card_fin m).symm)
        (fun i : Fin m ↦ (∑ r : Fin m, (c r) ^ 2) - (c i) ^ 2) 0 := by
  dsimp [topKEnergyIndices]

/-- Top-$k$ largest-energy wavelet coefficients $c^{(1:k)}$ retained from a subband. -/
noncomputable def topKEnergyCoeffs {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ) : Fin k → ℝ :=
  fun l ↦ c (topKEnergyIndices hk c l)

lemma topKEnergyCoeffs_def {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ) (l : Fin k) :
    topKEnergyCoeffs hk c l = c (topKEnergyIndices hk c l) := by
  dsimp [topKEnergyCoeffs]

/-- Concatenation of top-$k$ wavelet coefficients from $A_L$ and $D_L, \ldots, D_1$ into a
feature vector $v = [A_L^{(1:k)}, D_L^{(1:k)}, \ldots, D_1^{(1:k)}] \in \mathbb{R}^{(L+1)k}$. -/
noncomputable def concatSubbandFeatures (L k : ℕ) (aCoeffs : Fin k → ℝ)
    (dCoeffs : Fin L → Fin k → ℝ) : EuclideanSpace ℝ (Fin ((L + 1) * k)) :=
  (WithLp.equiv 2 (Fin ((L + 1) * k) → ℝ)).symm fun idx ↦
    let offset : Fin k := ⟨idx.1 % k, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero (by
      intro hk
      rw [hk, Nat.mul_zero] at idx
      exact Fin.elim0 idx))⟩
    if h0 : idx.1 / k = 0 then
      aCoeffs offset
    else
      if hlt : idx.1 / k - 1 < L then
        have hpos : 0 < L := Nat.zero_lt_of_lt hlt
        dCoeffs ⟨L - idx.1 / k, Nat.sub_lt hpos (Nat.pos_of_ne_zero h0)⟩ offset
      else
        0

lemma concatSubbandFeatures_apply (L k : ℕ) (aCoeffs : Fin k → ℝ)
    (dCoeffs : Fin L → Fin k → ℝ) (idx : Fin ((L + 1) * k)) :
    (concatSubbandFeatures L k aCoeffs dCoeffs).ofLp idx =
      let offset : Fin k := ⟨idx.1 % k, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero (by
        intro hk
        rw [hk, Nat.mul_zero] at idx
        exact Fin.elim0 idx))⟩
      if h0 : idx.1 / k = 0 then
        aCoeffs offset
      else
        if hlt : idx.1 / k - 1 < L then
          have hpos : 0 < L := Nat.zero_lt_of_lt hlt
          dCoeffs ⟨L - idx.1 / k, Nat.sub_lt hpos (Nat.pos_of_ne_zero h0)⟩ offset
        else
          0 := by
  dsimp [concatSubbandFeatures]

/-- Feature extraction embedding $(c, s) \mapsto (c, \Phi(s)) \in \mathcal{E}$ mapping labeled
signals into the classification fiber bundle total space (Section 3.2, Equation (10)). -/
def embedSample {Sig C : Type*} {d : ℕ} (Φ : Sig → EuclideanSpace ℝ (Fin d))
    (p : C × Sig) : TotalSpace C d :=
  ⟨p.1, Φ p.2⟩

lemma embedSample_def {Sig C : Type*} {d : ℕ} (Φ : Sig → EuclideanSpace ℝ (Fin d))
    (p : C × Sig) :
    embedSample Φ p = ⟨p.1, Φ p.2⟩ := by
  dsimp [embedSample]

@[simp]
lemma bundleProj_embedSample {Sig C : Type*} {d : ℕ} (Φ : Sig → EuclideanSpace ℝ (Fin d))
    (p : C × Sig) :
    bundleProj (embedSample Φ p) = p.1 := by
  dsimp [bundleProj, embedSample]

/-! ### 3. Diagonal Riemannian Metric and Manifold Carrier (Section 3.3) -/

/-- Exponential reparameterization $a_i = \exp(\theta_i)$ ensuring positive definiteness of the
diagonal Riemannian metric $G = \mathrm{diag}(a_1, \ldots, a_d)$ (Section 3.3). -/
noncomputable def metricWeights {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ Real.exp (θ.ofLp i)

lemma metricWeights_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    metricWeights θ i = Real.exp (θ.ofLp i) := by
  dsimp [metricWeights]

/-- Diagonal Riemannian metric tensor $G = \mathrm{diag}(a_1, \ldots, a_d)$ on $\mathbb{R}^d$. -/
@[expose] def metricTensor {d : ℕ} (a : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal a

lemma metricTensor_def {d : ℕ} (a : Fin d → ℝ) :
    metricTensor a = Matrix.diagonal a := by
  dsimp [metricTensor]

/-- Smooth constant diagonal Riemannian metric on `EuclideanSpace ℝ (Fin d)` induced by positive
weights $a_i > 0$, realized via `TauCeti.Manifold.matrixRiemannianMetric`. -/
@[expose] noncomputable def diagonalRiemannianMetric {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :=
  TauCeti.Manifold.matrixRiemannianMetric (fun _ ↦ metricTensor a)
    (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.diagonal ha)

/-- Feature fiber $\mathbb{R}^d$ equipped with the `TauCeti.WithMetric` Riemannian
manifold and metric-space structure induced by $G = \mathrm{diag}(a_1, \ldots, a_d)$. -/
abbrev FiberRiemannianSpace {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) : Type _ :=
  TauCeti.WithMetric (diagonalRiemannianMetric a ha)

/-- Diagonal Riemannian distance
$d_G(v_1, v_2) = \sqrt{\sum_{i=1}^d a_i (v_{1,i} - v_{2,i})^2}$ on $\mathbb{R}^d$,
instantiated via `Matrix.weightedDist (metricTensor a)`. -/
noncomputable def riemannianDist {d : ℕ} (a : Fin d → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.weightedDist (metricTensor a) v₁ v₂

/-- Squared diagonal Riemannian distance
$d_G^2(v_1, v_2) = \sum_{i=1}^d a_i (v_{1,i} - v_{2,i})^2$. -/
noncomputable def riemannianDistSq {d : ℕ} (a : Fin d → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, a i * (v₁.ofLp i - v₂.ofLp i) ^ 2

lemma riemannianDistSq_def {d : ℕ} (a : Fin d → ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDistSq a v₁ v₂ = ∑ i : Fin d, a i * (v₁.ofLp i - v₂.ofLp i) ^ 2 := by
  dsimp [riemannianDistSq]

lemma riemannianDist_def {d : ℕ} (a : Fin d → ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v₁ v₂ = Real.sqrt (∑ i : Fin d, a i * (v₁.ofLp i - v₂.ofLp i) ^ 2) := by
  rw [riemannianDist, Matrix.weightedDist_def, Matrix.weightedNorm_def,
    ← TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
    TauCeti.Manifold.matrixBilinearForm_apply, metricTensor_def]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, PiLp.sub_apply]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coordinatewise square-root rescaling map $v \mapsto (\sqrt{a_i} v_i)_{i=1}^d$. -/
noncomputable def sqrtScaleVec {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ Real.sqrt (a i) * v.ofLp i

@[simp]
lemma sqrtScaleVec_apply {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (sqrtScaleVec a v).ofLp i = Real.sqrt (a i) * v.ofLp i := by
  dsimp [sqrtScaleVec]

/-! ### 4. Sections, Prototypes, Semantic Graph, and Energy Functional (Sections 3.4–3.6) -/

/-- A section of $(\mathcal{E}, C, \pi)$ is a map $s : C \to \mathcal{E}$ satisfying
$\pi \circ s = \mathrm{id}_C$ (Definition 3.2). -/
abbrev BundleSection (C : Type*) (d : ℕ) : Type _ :=
  {s : C → TotalSpace C d // bundleProj ∘ s = id}

/-- Canonical equivalence between bundle sections $s : C \to \mathcal{E}$ and prototype maps
$v : C \to \mathbb{R}^d$ given by $s(c) = (c, v(c))$ (Section 3.4). -/
def sectionEquivPrototype (C : Type*) (d : ℕ) :
    BundleSection C d ≃ (C → EuclideanSpace ℝ (Fin d)) where
  toFun s c := (s.1 c).2
  invFun v := ⟨fun c ↦ ⟨c, v c⟩, by ext c; exact bundleProj_mk c (v c)⟩
  left_inv s := by
    ext c
    · have hc : bundleProj (s.1 c) = c := congrFun s.2 c
      rw [bundleProj_eq_proj] at hc
      exact hc.symm
    · rfl
  right_inv _ := rfl

@[simp]
lemma sectionEquivPrototype_apply {C : Type*} {d : ℕ} (s : BundleSection C d) (c : C) :
    sectionEquivPrototype C d s c = (s.1 c).2 := by
  dsimp [sectionEquivPrototype]

@[simp]
lemma sectionEquivPrototype_symm_apply {C : Type*} {d : ℕ}
    (v : C → EuclideanSpace ℝ (Fin d)) (c : C) :
    ((sectionEquivPrototype C d).symm v).1 c = ⟨c, v c⟩ := by
  dsimp [sectionEquivPrototype]

/-- Training sample indices belonging to category $c \in C$. -/
def classIndices {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (c : C) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ (D i).1 = c

lemma classIndices_def {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (c : C) :
    classIndices D c = Finset.univ.filter fun i ↦ (D i).1 = c := by
  dsimp [classIndices]

@[simp]
lemma mem_classIndices_iff {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (c : C) (i : Fin M) :
    i ∈ classIndices D c ↔ (D i).1 = c := by
  simp [classIndices]

/-- Prototype initialization $s^{(0)}(c) = \frac{1}{|D_c|} \sum_{v_i : c_i = c} v_i$
(Section 3.4). -/
noncomputable def initPrototype {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (c : C) : EuclideanSpace ℝ (Fin d) :=
  ((classIndices D c).card : ℝ)⁻¹ • ∑ i ∈ classIndices D c, (D i).2

lemma initPrototype_def {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (c : C) :
    initPrototype D c = ((classIndices D c).card : ℝ)⁻¹ • ∑ i ∈ classIndices D c, (D i).2 := by
  dsimp [initPrototype]

/-- Initial bundle section $s^{(0)} : C \to \mathcal{E}$ induced by class-mean prototypes. -/
noncomputable def initSection {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) : BundleSection C d :=
  (sectionEquivPrototype C d).symm (initPrototype D)

lemma initSection_def {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) :
    initSection D = (sectionEquivPrototype C d).symm (initPrototype D) := by
  dsimp [initSection]

/-- Top-$K$ highest cosine-similarity distinct semantic neighbor set $N(c) \subseteq C \setminus
\{c\}$ of category $c$ (Section 3.5). -/
noncomputable def topKSimilarNeighbors {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (emb : C → E) (K : ℕ) (c : C) (hK : K ≤ Fintype.card {c' : C // c' ≠ c}) : Finset C :=
  Finset.univ.image fun l : Fin K ↦
    (ProbabilityTheory.nearestNeighborEmbedding hK
      (fun c' : {c' : C // c' ≠ c} ↦
        1 - InnerProductSpace.cosineSimilarity (emb c) (emb c'.1))
      0 l).1

lemma topKSimilarNeighbors_def {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (emb : C → E) (K : ℕ) (c : C) (hK : K ≤ Fintype.card {c' : C // c' ≠ c}) :
    topKSimilarNeighbors emb K c hK =
      Finset.univ.image fun l : Fin K ↦
        (ProbabilityTheory.nearestNeighborEmbedding hK
          (fun c' : {c' : C // c' ≠ c} ↦
            1 - InnerProductSpace.cosineSimilarity (emb c) (emb c'.1))
          0 l).1 := by
  dsimp [topKSimilarNeighbors]

/-- Normalized semantic edge weight $w_{ij}$ over category neighborhood $N(c_i)$
(Section 3.5, Equation (18)). -/
noncomputable def normalizedEdgeWeight {C : Type*} (sim : C → C → ℝ)
    (neighbors : C → Finset C) (c₁ c₂ : C) : ℝ :=
  sim c₁ c₂ / ∑ c₃ ∈ neighbors c₁, sim c₁ c₃

lemma normalizedEdgeWeight_def {C : Type*} (sim : C → C → ℝ)
    (neighbors : C → Finset C) (c₁ c₂ : C) :
    normalizedEdgeWeight sim neighbors c₁ c₂ = sim c₁ c₂ / ∑ c₃ ∈ neighbors c₁, sim c₁ c₃ := by
  dsimp [normalizedEdgeWeight]

/-- Directed semantic adjacency graph $\mathcal{E}_{\mathrm{sem}}$ induced by neighborhoods
$N(c)$. -/
def semanticEdges {C : Type*} [Fintype C] [DecidableEq C] (neighbors : C → Finset C) :
    Finset (C × C) :=
  Finset.univ.biUnion fun c₁ ↦ (neighbors c₁).image fun c₂ ↦ (c₁, c₂)

lemma semanticEdges_def {C : Type*} [Fintype C] [DecidableEq C] (neighbors : C → Finset C) :
    semanticEdges neighbors =
      Finset.univ.biUnion fun c₁ ↦ (neighbors c₁).image fun c₂ ↦ (c₁, c₂) := by
  dsimp [semanticEdges]

/-- Attachment energy
$E_{\mathrm{attachment}}[s, G] = \frac{1}{M} \sum_{i=1}^M d_G^2(v_i, s(c_i))$. -/
noncomputable def attachmentEnergy {M : ℕ} {C : Type*} {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, riemannianDistSq a (D i).2 (s (D i).1)

/-- Tension energy $E_{\mathrm{tension}}[s, G] = \sum_{(c_i, c_j) \in \mathcal{E}_{\mathrm{sem}}}
w_{ij} d_G^2(s(c_i), s(c_j))$. -/
noncomputable def tensionEnergy {C : Type*} {d : ℕ}
    (edges : Finset (C × C)) (w : C × C → ℝ) (a : Fin d → ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e ∈ edges, w e * riemannianDistSq a (s e.1) (s e.2)

/-- Repulsion energy $E_{\mathrm{repulsion}}[s, G] =
\sum_{i \neq j} \max(0, \mathrm{margin} - d_G(s(c_i), s(c_j)))^2$. -/
noncomputable def repulsionEnergy {C : Type*} [Fintype C] {d : ℕ}
    (margin : ℝ) (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset C).offDiag,
    (max 0 (margin - riemannianDist a (s p.1) (s p.2))) ^ 2

/-- Unified variational energy functional $E[s, G]$ (Section 3.5–3.6). -/
noncomputable def variationalEnergy {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ) (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d)) : ℝ :=
  attachmentEnergy D a s + lam₁ * tensionEnergy edges w a s + lam₂ * repulsionEnergy margin a s

/-- Variational energy $E[s, G(\theta)]$ under exponential diagonal metric parameterization. -/
noncomputable def expVariationalEnergy {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  variationalEnergy D edges w margin lam₁ lam₂ (metricWeights θ) s

/-- Variational energy functional evaluated directly on bundle sections $s : C \to \mathcal{E}$
and total-space training samples $\mathcal{D} \subset \mathcal{E}$. -/
noncomputable def bundleVariationalEnergy {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → TotalSpace C d) (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ) (a : Fin d → ℝ) (s : BundleSection C d) : ℝ :=
  variationalEnergy (fun i ↦ ((D i).proj, (D i).2)) edges w margin lam₁ lam₂ a
    (sectionEquivPrototype C d s)

lemma attachmentEnergy_def {M : ℕ} {C : Type*} {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    attachmentEnergy D a s = (M : ℝ)⁻¹ * ∑ i : Fin M, riemannianDistSq a (D i).2 (s (D i).1) := by
  dsimp [attachmentEnergy]

lemma tensionEnergy_def {C : Type*} {d : ℕ}
    (edges : Finset (C × C)) (w : C × C → ℝ) (a : Fin d → ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    tensionEnergy edges w a s = ∑ e ∈ edges, w e * riemannianDistSq a (s e.1) (s e.2) := by
  dsimp [tensionEnergy]

lemma repulsionEnergy_def {C : Type*} [Fintype C] {d : ℕ}
    (margin : ℝ) (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d)) :
    repulsionEnergy margin a s =
      ∑ p ∈ (Finset.univ : Finset C).offDiag,
        (max 0 (margin - riemannianDist a (s p.1) (s p.2))) ^ 2 := by
  dsimp [repulsionEnergy]

lemma variationalEnergy_def {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ) (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d)) :
    variationalEnergy D edges w margin lam₁ lam₂ a s =
      attachmentEnergy D a s + lam₁ * tensionEnergy edges w a s +
        lam₂ * repulsionEnergy margin a s := by
  dsimp [variationalEnergy]

lemma expVariationalEnergy_def {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    expVariationalEnergy D edges w margin lam₁ lam₂ s θ =
      variationalEnergy D edges w margin lam₁ lam₂ (metricWeights θ) s := by
  dsimp [expVariationalEnergy]

lemma bundleVariationalEnergy_def {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → TotalSpace C d) (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ) (a : Fin d → ℝ) (s : BundleSection C d) :
    bundleVariationalEnergy D edges w margin lam₁ lam₂ a s =
      variationalEnergy (fun i ↦ ((D i).proj, (D i).2)) edges w margin lam₁ lam₂ a
        (sectionEquivPrototype C d s) := by
  dsimp [bundleVariationalEnergy]

end Papers.arxiv_2512_01151
