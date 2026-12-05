module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Prelims
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Resampling Markov Chains, Graph Fourier Analysis, and Planted Clique Pushforwards

Formalizes the vertex-resampling and permuted vertex-resampling Markov chains of Section 2.1,
Section 3 (`example:low-degree`), Section 5 (`fact:eigen`, `anti.tex:6-17`), and Section 6
(`fact:inclusion`, `a3.tex`) of Ansh Nagda and Prasad Raghavendra, *On optimal distinguishers for
Planted Clique* (`arXiv:2505.01990`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `expectPMF_erdosRenyi_graphChi`, `innerPMF_erdosRenyi_graphChi`, `pmf_eq_of_expect_graphChi`:
  orthonormality and uniqueness of the graph Fourier basis $\{\chi_S\}$ under $G(n, 1/2)$.
* `expectPMF_plantedClique_graphChi`: exact Fourier moments
  $\mathbb{E}_{G(n,1/2,q)}[\chi_S(G)] = q^{|V(S)|}$ (`a3.tex:7-13`).
* `noiseOp_vertexResample_graphChi`: `fact:eigen` (`planted_clique.tex:36-38`), showing
  $T_p \chi_S = p^{|V(S)|} \chi_S$.
* `vertexResample_isReversible`, `permuteChain_isReversible`, `permutedVertexResample_isReversible`,
  `permutedVertexResample_psd`: reversibility and positive semidefiniteness of $M_p$ and
  $M^{\mathrm{sym}}_p$ with respect to $G(n, 1/2)$.
* `markovPushforward_vertexResample_plantedClique`,
  `markovPushforward_permutedVertexResample_plantedClique`: pushforward identity
  $M_p(G(n, 1/2, q)) = M^{\mathrm{sym}}_p(G(n, 1/2, q)) = G(n, 1/2, p q)$.
* `example_lowDegree_vertexResample`, `fact_inclusion_permutedVertexResample`: spectral
  containment $\lambda_{|\cdot| > \varepsilon}(T) \subseteq \mathcal{F}_{\le d}$
  (`example:low-degree`, `t2.tex:8`; `fact:inclusion`, `applications.tex:29-31`).
* `tractableBasis_lowDegreeGraphs`: explicit `TractableBasis` for $\mathcal{F}_{\le d}$ over
  $G(n, 1/2)$ with tractability parameter $q = (n^2 + 1)^d$.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Graph Fourier Basis on $G(n, 1/2)$ and Exact Planted Clique Moments -/

section GraphFourier

/-- Expectation of a graph Fourier character $\chi_S$ under $G(n, 1/2)$. -/
theorem expectPMF_erdosRenyi_graphChi (n : ℕ) (S : Finset (Edge n)) :
    expectPMF (erdosRenyi n) (graphChi n S) = if S = ∅ then 1 else 0 := by
  rw [erdosRenyi_eq_uniform, expectPMF_uniformOfFintype]
  have hrew : (fun G : GraphBits n ↦ graphChi n S G) =
      fun G ↦ (-1 : ℝ) ^ S.card * Cslib.BitString.chi ℝ S G :=
    funext (graphChi_eq_neg_one_pow_mul_chi n S)
  rw [hrew, ← mul_expect]
  by_cases hS : S = ∅
  · subst hS
    simp [Cslib.BitString.chi]
  · simp only [hS, ↓reduceIte]
    have h0 : 𝔼 G : GraphBits n, Cslib.BitString.chi ℝ S G = 0 := by
      have horth := Cslib.BitString.expect_chi_mul_chi (ι := Edge n) S ∅
      simpa [Cslib.BitString.chi, hS] using horth
    rw [h0, mul_zero]

/-- Orthonormality of graph Fourier characters $\chi_S$ under $G(n, 1/2)$. -/
theorem innerPMF_erdosRenyi_graphChi (n : ℕ) (S T : Finset (Edge n)) :
    innerPMF (erdosRenyi n) (graphChi n S) (graphChi n T) = if S = T then 1 else 0 := by
  classical
  have hprod (G : GraphBits n) : graphChi n S G * graphChi n T G = graphChi n (symmDiff S T) G := by
    have hchi (U : Finset (Edge n)) :
        graphChi n U G = (-1 : ℝ) ^ U.card * Cslib.BitString.chi ℝ U G :=
      graphChi_eq_neg_one_pow_mul_chi n U G
    rw [hchi S, hchi T, hchi (symmDiff S T)]
    have hmul : Cslib.BitString.chi ℝ S G * Cslib.BitString.chi ℝ T G =
        Cslib.BitString.chi ℝ (symmDiff S T) G := Cslib.BitString.chi_mul_chi S T G
    have hparity : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card = (-1 : ℝ) ^ (symmDiff S T).card := by
      rw [← pow_add]
      have hcard : (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
        have h1 := card_sdiff_add_card_inter S T
        have h2 := card_sdiff_add_card_inter T S
        have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
        have hsd : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
          rw [symmDiff_def, card_union_of_disjoint hdisj]
        rw [inter_comm] at h2
        omega
      rw [← hcard, pow_add, pow_mul]
      norm_num
    linear_combination (Cslib.BitString.chi ℝ S G * Cslib.BitString.chi ℝ T G) * hparity +
      (-1 : ℝ) ^ (symmDiff S T).card * hmul
  rw [innerPMF_eq_expectPMF]
  simp_rw [hprod]
  rw [expectPMF_erdosRenyi_graphChi]
  simp

/-- Fourier expansion of any function $f : \mathrm{GraphBits}\ n \to \mathbb{R}$ in the
$\{\chi_S\}$ basis. -/
theorem sum_innerPMF_mul_graphChi (n : ℕ) (f : GraphBits n → ℝ) (G : GraphBits n) :
    ∑ S : Finset (Edge n), innerPMF (erdosRenyi n) f (graphChi n S) * graphChi n S G = f G := by
  have hterm (S : Finset (Edge n)) :
      innerPMF (erdosRenyi n) f (graphChi n S) * graphChi n S G =
        Cslib.BitString.fourierCoeff f S * Cslib.BitString.chi ℝ S G := by
    rw [innerPMF_eq_expectPMF, erdosRenyi_eq_uniform, expectPMF_uniformOfFintype]
    have h1 : (fun H ↦ f H * graphChi n S H) =
        fun H ↦ (-1 : ℝ) ^ S.card * (f H * Cslib.BitString.chi ℝ S H) :=
      funext fun H ↦ by rw [graphChi_eq_neg_one_pow_mul_chi]; ring
    rw [h1, ← mul_expect, graphChi_eq_neg_one_pow_mul_chi,
      ← Cslib.BitString.fourierCoeff]
    have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (Cslib.BitString.fourierCoeff f S * Cslib.BitString.chi ℝ S G) * hsq
  simp_rw [hterm]
  exact Cslib.BitString.sum_fourierCoeff_mul_chi f G

/-- Uniqueness of PMFs on `GraphBits n` determined by their graph Fourier moments
$\mathbb{E}_P[\chi_S]$. -/
theorem pmf_eq_of_expect_graphChi {n : ℕ} {P Q : PMF (GraphBits n)}
    (h : ∀ S : Finset (Edge n), expectPMF P (graphChi n S) = expectPMF Q (graphChi n S)) :
    P = Q := by
  classical
  have hE (f : GraphBits n → ℝ) : expectPMF P f = expectPMF Q f := by
    have hf : f = fun G ↦ ∑ S : Finset (Edge n),
        innerPMF (erdosRenyi n) f (graphChi n S) * graphChi n S G :=
      funext fun G ↦ (sum_innerPMF_mul_graphChi n f G).symm
    conv_lhs => rw [hf]
    conv_rhs => rw [hf]
    simp_rw [expectPMF_sum, expectPMF_const_mul, h]
  ext G
  have h1 := hE (fun H ↦ if H = G then (1 : ℝ) else 0)
  have hval (μ : PMF (GraphBits n)) :
      expectPMF μ (fun H ↦ if H = G then (1 : ℝ) else 0) = (μ G).toReal := by
    rw [expectPMF_eq_sum, Finset.sum_eq_single G]
    · simp
    · intro H _ hHG; simp [hHG]
    · intro hmem; exact False.elim (hmem (mem_univ G))
  rw [hval P, hval Q] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top G) (Q.apply_ne_top G)).mp h1

/-- Probability under `bernoulliPi n q` that every vertex in `V` is selected is `q ^ V.card`. -/
theorem expectPMF_bernoulliPi_indicator_all (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (V : Finset (Fin n)) :
    expectPMF (bernoulliPi n q hq0 hq1)
      (fun x ↦ if ∀ v ∈ V, x v = true then (1 : ℝ) else 0) = q ^ V.card := by
  rw [expectPMF_bernoulliPi]
  have hprod (x : Fin n → Bool) :
      (if ∀ v ∈ V, x v = true then (1 : ℝ) else 0) =
        ∏ v : Fin n, if v ∈ V then (if x v then (1 : ℝ) else 0) else 1 := by
    split_ifs with h
    · symm
      refine prod_eq_one fun v _ ↦ ?_
      by_cases hv : v ∈ V
      · simp [hv, h v hv]
      · simp [hv]
    · push Not at h
      obtain ⟨v₀, hv₀, hxv₀⟩ := h
      symm
      refine prod_eq_zero (mem_univ v₀) ?_
      simp [hv₀, hxv₀]
  rw [show (fun x : Fin n → Bool ↦ if ∀ v ∈ V, x v = true then (1 : ℝ) else 0) =
      fun x ↦ ∏ v : Fin n, if v ∈ V then (if x v then (1 : ℝ) else 0) else 1 from funext hprod,
    Cslib.BitString.bernoulliAverage_prod (g := fun v b ↦
      if v ∈ V then (if b then (1 : ℝ) else 0) else 1)]
  have hprod_eq : (∏ v : Fin n,
        ((1 - q) * (if v ∈ V then (if false = true then (1 : ℝ) else 0) else 1) +
          q * (if v ∈ V then (if true = true then (1 : ℝ) else 0) else 1))) =
      ∏ v : Fin n, if v ∈ V then q else 1 := by
    refine prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ V <;> simp [hv]
  rw [hprod_eq, prod_ite_mem, univ_inter, prod_const]

/-- Exact Planted Clique Fourier moments (`a3.tex:7-13`):
$\mathbb{E}_{G \sim G(n, 1/2, q)}[\chi_S(G)] =
  q^{|V(S)|}$ for every $S \subseteq \binom{[n]}{2}$. -/
theorem expectPMF_plantedClique_graphChi (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset (Edge n)) :
    expectPMF (plantedClique n q hq0 hq1) (graphChi n S) = q ^ (edgeVertices n S).card := by
  classical
  rw [plantedClique_eq_bind, expectPMF_bind]
  have hinner (x : Fin n → Bool) :
      expectPMF ((erdosRenyi n).map (plantClique x)) (graphChi n S) =
        if ∀ v ∈ edgeVertices n S, x v = true then 1 else 0 := by
    rw [expectPMF_map]
    let Ekeep : Finset (Edge n) := S.filter fun e ↦ x e.1.1 = true ∧ x e.1.2 = true
    let Efree : Finset (Edge n) := S.filter fun e ↦ ¬(x e.1.1 = true ∧ x e.1.2 = true)
    have hpt (G : GraphBits n) : graphChi n S (plantClique x G) = graphChi n Efree G := by
      rw [graphChi_eq_prod, graphChi_eq_prod, ← prod_filter_mul_prod_filter_not S
        (fun e ↦ x e.1.1 = true ∧ x e.1.2 = true)]
      have h1 : ∏ e ∈ Ekeep, signOfBool (plantClique x G e) = 1 := by
        refine prod_eq_one fun e he ↦ ?_
        have hx := (mem_filter.mp he).2
        simp [plantClique_eq_or, hx.1, hx.2, signOfBool_eq_ite]
      have h2 : ∏ e ∈ Efree, signOfBool (plantClique x G e) =
          ∏ e ∈ Efree, signOfBool (G e) := by
        refine prod_congr rfl fun e he ↦ ?_
        have hx := (mem_filter.mp he).2
        have hfalse : (x e.1.1 && x e.1.2) = false := by
          cases h1 : x e.1.1 <;> cases h2 : x e.1.2 <;> simp_all
        simp [plantClique_eq_or, hfalse]
      change (∏ e ∈ Ekeep, signOfBool (plantClique x G e)) *
          (∏ e ∈ Efree, signOfBool (plantClique x G e)) = _
      rw [h1, one_mul, h2]
    simp_rw [hpt, expectPMF_erdosRenyi_graphChi]
    have hiff : Efree = ∅ ↔ ∀ v ∈ edgeVertices n S, x v = true := by
      constructor
      · intro hemp v hv
        obtain ⟨e, heS, rfl | rfl⟩ := mem_edgeVertices_iff.mp hv
        · by_contra hne
          have hmem : e ∈ Efree := mem_filter.mpr ⟨heS, fun h ↦ hne h.1⟩
          rw [hemp] at hmem; simp at hmem
        · by_contra hne
          have hmem : e ∈ Efree := mem_filter.mpr ⟨heS, fun h ↦ hne h.2⟩
          rw [hemp] at hmem; simp at hmem
      · intro hall
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heS, hnot⟩ := mem_filter.mp he
        have hend := endpoints_mem_edgeVertices heS
        exact hnot ⟨hall _ hend.1, hall _ hend.2⟩
    simp only [hiff]
  simp_rw [hinner]
  exact expectPMF_bernoulliPi_indicator_all n hq0 hq1 (edgeVertices n S)

end GraphFourier

/-! ### Eigenvalues, Reversibility, PSD, and Pushforwards of $M_p$ and $M^{\mathrm{sym}}_p$ -/

section VertexResamplingProps

/-- General criterion: if a Markov chain's noise operator is symmetric on $L^2(\pi)$, then the
chain is reversible with respect to $\pi$. -/
theorem isReversible_of_innerPMF_noiseOp_symm {Ω : Type*} [Fintype Ω]
    {M : MarkovChain Ω} {π : PMF Ω}
    (hsym : ∀ f g : Ω → ℝ, innerPMF π f (noiseOp M g) = innerPMF π (noiseOp M f) g) :
    M.IsReversible π := by
  classical
  intro x y
  let fx : Ω → ℝ := fun z ↦ if z = x then 1 else 0
  let gy : Ω → ℝ := fun z ↦ if z = y then 1 else 0
  have h := hsym fx gy
  have hL : innerPMF π fx (noiseOp M gy) = (π x).toReal * (M x y).toReal := by
    rw [innerPMF_eq_expectPMF, expectPMF_eq_sum, Finset.sum_eq_single x]
    · simp only [fx, ↓reduceIte, one_mul, noiseOp_eq_stepOp, MarkovChain.stepOp_apply]
      rw [Finset.sum_eq_single y]
      · simp [gy]
      · intro z _ hzy; simp [gy, hzy]
      · intro hm; exact False.elim (hm (mem_univ y))
    · intro z _ hzx; simp [fx, hzx]
    · intro hm; exact False.elim (hm (mem_univ x))
  have hR : innerPMF π (noiseOp M fx) gy = (π y).toReal * (M y x).toReal := by
    rw [innerPMF_eq_expectPMF, expectPMF_eq_sum, Finset.sum_eq_single y]
    · simp only [gy, ↓reduceIte, mul_one, noiseOp_eq_stepOp, MarkovChain.stepOp_apply]
      rw [Finset.sum_eq_single x]
      · simp [fx]
      · intro z _ hzx; simp [fx, hzx]
      · intro hm; exact False.elim (hm (mem_univ x))
    · intro z _ hzy; simp [gy, hzy]
    · intro hm; exact False.elim (hm (mem_univ y))
  rw [hL, hR, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul] at h
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (π.apply_ne_top x) ((M x).apply_ne_top y))
    (ENNReal.mul_ne_top (π.apply_ne_top y) ((M y).apply_ne_top x))).mp h

/-- **Eigenvalue formula for the vertex-resampling operator** (`fact:eigen`,
`planted_clique.tex:36-38`): $T_p \chi_S =
  p^{|V(S)|} \chi_S$ for every $S \subseteq \binom{[n]}{2}$. -/
theorem noiseOp_vertexResample_graphChi (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Edge n)) :
    noiseOp (vertexResample n p hp0 hp1) (graphChi n S) =
      p ^ (edgeVertices n S).card • graphChi n S := by
  classical
  funext G
  rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, Pi.smul_apply, smul_eq_mul, ← expectPMF_eq_sum]
  rw [vertexResample_step_eq, expectPMF_bind]
  have hinner (z : Fin n → Bool) :
      expectPMF ((erdosRenyi n).map fun R e ↦ if z e.1.1 && z e.1.2 then G e else R e)
        (graphChi n S) =
      (if ∀ v ∈ edgeVertices n S, z v = true then (1 : ℝ) else 0) * graphChi n S G := by
    rw [expectPMF_map]
    let Ekeep : Finset (Edge n) := S.filter fun e ↦ z e.1.1 = true ∧ z e.1.2 = true
    let Efree : Finset (Edge n) := S.filter fun e ↦ ¬(z e.1.1 = true ∧ z e.1.2 = true)
    have hpt (R : GraphBits n) :
        graphChi n S (fun e ↦ if z e.1.1 && z e.1.2 then G e else R e) =
          graphChi n Ekeep G * graphChi n Efree R := by
      rw [graphChi_eq_prod, graphChi_eq_prod, graphChi_eq_prod, ← prod_filter_mul_prod_filter_not S
        (fun e ↦ z e.1.1 = true ∧ z e.1.2 = true)]
      congr 1
      · refine prod_congr rfl fun e he ↦ ?_
        have hz := (mem_filter.mp he).2
        simp [hz.1, hz.2]
      · refine prod_congr rfl fun e he ↦ ?_
        have hz := (mem_filter.mp he).2
        have hfalse : (z e.1.1 && z e.1.2) = false := by
          cases h1 : z e.1.1 <;> cases h2 : z e.1.2 <;> simp_all
        simp [hfalse]
    simp_rw [hpt, expectPMF_const_mul, expectPMF_erdosRenyi_graphChi]
    have hiff : Efree = ∅ ↔ ∀ v ∈ edgeVertices n S, z v = true := by
      constructor
      · intro hemp v hv
        obtain ⟨e, heS, rfl | rfl⟩ := mem_edgeVertices_iff.mp hv
        · by_contra hne
          have hmem : e ∈ Efree := mem_filter.mpr ⟨heS, fun h ↦ hne h.1⟩
          rw [hemp] at hmem; simp at hmem
        · by_contra hne
          have hmem : e ∈ Efree := mem_filter.mpr ⟨heS, fun h ↦ hne h.2⟩
          rw [hemp] at hmem; simp at hmem
      · intro hall
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heS, hnot⟩ := mem_filter.mp he
        have hend := endpoints_mem_edgeVertices heS
        exact hnot ⟨hall _ hend.1, hall _ hend.2⟩
    have hite : (if ∀ v ∈ edgeVertices n S, z v = true then (1 : ℝ) else 0) =
        if Efree = ∅ then 1 else 0 := ite_congr (propext hiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hite]
    by_cases h1 : Efree = ∅
    · have h2 := hiff.mp h1
      have hEkeep : Ekeep = S := by
        ext e; simp only [Ekeep, mem_filter, and_iff_left_iff_imp]
        intro heS; have hend := endpoints_mem_edgeVertices heS
        exact ⟨h2 _ hend.1, h2 _ hend.2⟩
      simp [h1, hEkeep]
    · simp [h1]
  simp_rw [hinner, expectPMF_mul_const]
  rw [expectPMF_bernoulliPi_indicator_all n hp0 hp1 (edgeVertices n S)]

/-- Action of a vertex permutation $\pi$ on `graphChi n S`:
$\chi_S(\pi \cdot G) = \chi_{\pi^{-1}(S)}(G)$. -/
theorem graphChi_permuteGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Edge n))
    (G : GraphBits n) :
    graphChi n S (permuteGraph π G) =
      graphChi n (S.map (permuteEdgeEquiv π⁻¹).toEmbedding) G := by
  rw [graphChi_eq_prod, graphChi_eq_prod, prod_map]
  rfl

/-- Vertex permutation preserves `|V(S)|`: `|V(π(S))| = |V(S)|`. -/
theorem card_edgeVertices_permuteEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Edge n)) :
    (edgeVertices n (S.map (permuteEdgeEquiv π).toEmbedding)).card = (edgeVertices n S).card := by
  have heq : edgeVertices n (S.map (permuteEdgeEquiv π).toEmbedding) =
      (edgeVertices n S).map π.toEmbedding := by
    ext v
    simp only [mem_edgeVertices_iff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨e, ⟨e₀, he₀, rfl⟩, hv⟩
      change v = (permuteEdge π e₀).1.1 ∨ v = (permuteEdge π e₀).1.2 at hv
      have hset : v = π e₀.1.1 ∨ v = π e₀.1.2 := by
        rw [permuteEdge_eq_ite] at hv
        split_ifs at hv
        · exact hv
        · exact hv.symm
      rcases hset with rfl | rfl
      · exact ⟨e₀.1.1, ⟨e₀, he₀, Or.inl rfl⟩, rfl⟩
      · exact ⟨e₀.1.2, ⟨e₀, he₀, Or.inr rfl⟩, rfl⟩
    · rintro ⟨u, ⟨e₀, he₀, rfl | rfl⟩, rfl⟩
      · refine ⟨permuteEdge π e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        rw [permuteEdge_eq_ite]; split_ifs <;> simp
      · refine ⟨permuteEdge π e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        rw [permuteEdge_eq_ite]; split_ifs <;> simp
  rw [heq, card_map]

/-- Inner product symmetry and PSD of `vertexResample` on $L^2(G(n, 1/2))$. -/
theorem vertexResample_isReversible (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (vertexResample n p hp0 hp1).IsReversible (erdosRenyi n) := by
  refine isReversible_of_innerPMF_noiseOp_symm fun f g ↦ ?_
  have hinner (a b : GraphBits n → ℝ) :
      innerPMF (erdosRenyi n) a (noiseOp (vertexResample n p hp0 hp1) b) =
        ∑ S : Finset (Edge n),
          p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) a (graphChi n S) *
            innerPMF (erdosRenyi n) b (graphChi n S) := by
    have hb : b = ∑ S : Finset (Edge n),
        innerPMF (erdosRenyi n) b (graphChi n S) • graphChi n S := by
      funext G; simpa using (sum_innerPMF_mul_graphChi n b G).symm
    conv_lhs => rw [hb, map_sum]
    have hTb : ∑ S : Finset (Edge n),
        noiseOp (vertexResample n p hp0 hp1)
          (innerPMF (erdosRenyi n) b (graphChi n S) • graphChi n S) =
        fun G ↦ ∑ S : Finset (Edge n),
          (p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) b (graphChi n S)) *
            graphChi n S G := by
      funext G
      simp only [Finset.sum_apply, map_smul, noiseOp_vertexResample_graphChi,
        Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun S _ ↦ by ring
    rw [hTb, innerPMF_eq_expectPMF]
    simp_rw [mul_sum, expectPMF_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    have hpt : (fun G ↦ a G * (p ^ (edgeVertices n S).card *
          innerPMF (erdosRenyi n) b (graphChi n S) * graphChi n S G)) =
        fun G ↦ (p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) b (graphChi n S)) *
          (a G * graphChi n S G) := funext fun G ↦ by ring
    rw [hpt, expectPMF_const_mul, ← innerPMF_eq_expectPMF]
    ring
  rw [hinner f g, innerPMF_symm, hinner g f]
  exact sum_congr rfl fun S _ ↦ by ring

/-- `vertexResample` is positive semidefinite on $L^2(G(n, 1/2))$. -/
theorem vertexResample_psd (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : GraphBits n → ℝ) :
    0 ≤ innerPMF (erdosRenyi n) f (noiseOp (vertexResample n p hp0 hp1) f) := by
  have hinner :
      innerPMF (erdosRenyi n) f (noiseOp (vertexResample n p hp0 hp1) f) =
        ∑ S : Finset (Edge n),
          p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) f (graphChi n S) ^ 2 := by
    have hf : f = ∑ S : Finset (Edge n),
        innerPMF (erdosRenyi n) f (graphChi n S) • graphChi n S := by
      funext G; simpa using (sum_innerPMF_mul_graphChi n f G).symm
    conv_lhs => arg 3; rw [hf, map_sum]
    have hTf : ∑ S : Finset (Edge n),
        noiseOp (vertexResample n p hp0 hp1)
          (innerPMF (erdosRenyi n) f (graphChi n S) • graphChi n S) =
        fun G ↦ ∑ S : Finset (Edge n),
          (p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) f (graphChi n S)) *
            graphChi n S G := by
      funext G
      simp only [Finset.sum_apply, map_smul, noiseOp_vertexResample_graphChi,
        Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun S _ ↦ by ring
    rw [hTf, innerPMF_eq_expectPMF]
    simp_rw [mul_sum, expectPMF_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    have hpt : (fun G ↦ f G * (p ^ (edgeVertices n S).card *
          innerPMF (erdosRenyi n) f (graphChi n S) * graphChi n S G)) =
        fun G ↦ (p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) f (graphChi n S)) *
          (f G * graphChi n S G) := funext fun G ↦ by ring
    rw [hpt, expectPMF_const_mul, ← innerPMF_eq_expectPMF]
    ring
  rw [hinner]
  exact sum_nonneg fun S _ ↦ mul_nonneg (pow_nonneg hp0 _) (sq_nonneg _)

/-- `permuteChain n` is reversible with respect to `erdosRenyi n`. -/
theorem permuteChain_isReversible (n : ℕ) :
    (permuteChain n).IsReversible (erdosRenyi n) := by
  refine isReversible_of_innerPMF_noiseOp_symm fun f g ↦ ?_
  have hstep (h : GraphBits n → ℝ) (G : GraphBits n) :
      noiseOp (permuteChain n) h G =
        expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦ h (permuteGraph π G)) := by
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
    exact expectPMF_map _ _ _
  have hL : innerPMF (erdosRenyi n) f (noiseOp (permuteChain n) g) =
      expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦
        expectPMF (erdosRenyi n) (fun G ↦ f G * g (permuteGraph π G))) := by
    rw [innerPMF_eq_expectPMF]
    simp_rw [hstep, expectPMF_eq_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ ↦ ?_
    refine sum_congr rfl fun G _ ↦ ?_
    ring
  have hR : innerPMF (erdosRenyi n) (noiseOp (permuteChain n) f) g =
      expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦
        expectPMF (erdosRenyi n) (fun G ↦ f (permuteGraph π G) * g G)) := by
    rw [innerPMF_eq_expectPMF]
    simp_rw [hstep, expectPMF_eq_sum, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ ↦ ?_
    refine sum_congr rfl fun G _ ↦ ?_
    ring
  rw [hL, hR]
  -- Reindex `π ↦ π⁻¹` and `G ↦ permuteGraph π G`.
  have hinv (π : Equiv.Perm (Fin n)) :
      expectPMF (erdosRenyi n) (fun G ↦ f G * g (permuteGraph π G)) =
        expectPMF (erdosRenyi n) (fun G ↦ f (permuteGraph π⁻¹ G) * g G) := by
    simp only [expectPMF_eq_sum, erdosRenyi_eq_uniform, PMF.uniformOfFintype_apply]
    rw [← Equiv.sum_comp (permuteGraphEquiv π⁻¹)]
    refine sum_congr rfl fun G _ ↦ ?_
    congr 2
    have hpg : permuteGraph π (permuteGraph π⁻¹ G) = G := (permuteGraphEquiv π).right_inv G
    simpa [permuteGraphEquiv_eq_permuteGraph] using congrArg g hpg
  simp_rw [hinv]
  simp only [expectPMF_eq_sum, PMF.uniformOfFintype_apply]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun π ↦
    ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹).toReal *
      expectPMF (erdosRenyi n) (fun G ↦ f (permuteGraph π G) * g G)

/-- `noiseOp (permuteChain n)` commutes with `noiseOp (vertexResample n p)`. -/
theorem noiseOp_permuteChain_comm_vertexResample (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : GraphBits n → ℝ) :
    noiseOp (permuteChain n) (noiseOp (vertexResample n p hp0 hp1) f) =
      noiseOp (vertexResample n p hp0 hp1) (noiseOp (permuteChain n) f) := by
  have hchi (S : Finset (Edge n)) :
      noiseOp (permuteChain n) (noiseOp (vertexResample n p hp0 hp1) (graphChi n S)) =
        noiseOp (vertexResample n p hp0 hp1) (noiseOp (permuteChain n) (graphChi n S)) := by
    rw [noiseOp_vertexResample_graphChi, map_smul]
    have hP : noiseOp (permuteChain n) (graphChi n S) =
        ∑ π : Equiv.Perm (Fin n),
          ((PMF.uniformOfFintype (Equiv.Perm (Fin n)) π).toReal) •
            graphChi n (S.map (permuteEdgeEquiv π⁻¹).toEmbedding) := by
      funext G
      rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
      change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteGraph π G))
        (graphChi n S) = _
      rw [expectPMF_map, expectPMF_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, graphChi_permuteGraph]
    rw [hP, map_sum, Finset.smul_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [map_smul, noiseOp_vertexResample_graphChi, card_edgeVertices_permuteEdge, smul_comm]
  have hf : f = ∑ S : Finset (Edge n),
      innerPMF (erdosRenyi n) f (graphChi n S) • graphChi n S := by
    funext G; simpa using (sum_innerPMF_mul_graphChi n f G).symm
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp_rw [map_sum, map_smul, hchi]

/-- `noiseOp (permuteChain n)` is idempotent (`P² = P`). -/
theorem noiseOp_permuteChain_idemp (n : ℕ) (f : GraphBits n → ℝ) :
    noiseOp (permuteChain n) (noiseOp (permuteChain n) f) = noiseOp (permuteChain n) f := by
  funext G
  have hstep (h : GraphBits n → ℝ) (H : GraphBits n) :
      noiseOp (permuteChain n) h H =
        expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦ h (permuteGraph π H)) := by
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
    exact expectPMF_map _ _ _
  rw [hstep, hstep]
  simp_rw [hstep]
  have hcomp (π₁ π₂ : Equiv.Perm (Fin n)) :
      permuteGraph π₂ (permuteGraph π₁ G) = permuteGraph (π₂ * π₁) G := by
    funext e
    simp only [permuteGraph_eq_comp]
    congr 1
    have h1 : permuteEdge (π₂ * π₁)⁻¹ e = permuteEdge π₁⁻¹ (permuteEdge π₂⁻¹ e) := by
      have hpair (σ : Equiv.Perm (Fin n)) (e₀ : Edge n) :
          ({(permuteEdge σ e₀).1.1, (permuteEdge σ e₀).1.2} : Finset (Fin n)) =
            {σ e₀.1.1, σ e₀.1.2} := by
        rw [permuteEdge_eq_ite]
        split_ifs
        · rfl
        · exact Finset.pair_comm _ _
      have heq_pair :
          ({(permuteEdge (π₂ * π₁)⁻¹ e).1.1, (permuteEdge (π₂ * π₁)⁻¹ e).1.2} : Finset (Fin n)) =
          {(permuteEdge π₁⁻¹ (permuteEdge π₂⁻¹ e)).1.1,
            (permuteEdge π₁⁻¹ (permuteEdge π₂⁻¹ e)).1.2} := by
        rw [hpair, hpair, mul_inv_rev]
        have h2 := hpair π₂⁻¹ e
        have hmem : ∀ v, (v = (permuteEdge π₂⁻¹ e).1.1 ∨ v = (permuteEdge π₂⁻¹ e).1.2) ↔
            (v = π₂⁻¹ e.1.1 ∨ v = π₂⁻¹ e.1.2) := by
          intro v
          have := Finset.ext_iff.mp h2 v
          simpa only [mem_insert, mem_singleton] using this
        ext u
        simp only [mem_insert, mem_singleton, Equiv.Perm.mul_apply]
        constructor
        · rintro (rfl | rfl)
          · rcases (hmem (π₂⁻¹ e.1.1)).mpr (Or.inl rfl) with he | he <;> simp [← he]
          · rcases (hmem (π₂⁻¹ e.1.2)).mpr (Or.inr rfl) with he | he <;> simp [← he]
        · rintro (rfl | rfl)
          · rcases (hmem (permuteEdge π₂⁻¹ e).1.1).mp (Or.inl rfl) with he | he <;> simp [he]
          · rcases (hmem (permuteEdge π₂⁻¹ e).1.2).mp (Or.inr rfl) with he | he <;> simp [he]
      have hedge_eq {e₁ e₂ : Edge n}
          (h : ({e₁.1.1, e₁.1.2} : Finset (Fin n)) = {e₂.1.1, e₂.1.2}) : e₁ = e₂ := by
        apply Subtype.ext
        have ha : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← h]; simp
        have hb : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← h]; simp
        rcases mem_insert.mp ha with h11 | h12
        · rcases mem_insert.mp hb with h21 | h22
          · exact False.elim (e₁.2.ne (h11.trans h21.symm))
          · exact Prod.ext h11 (mem_singleton.mp h22)
        · rcases mem_insert.mp hb with h21 | h22
          · have h12' := mem_singleton.mp h12
            have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2
            have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2
            rw [h12', h21] at hlt1
            exact False.elim (lt_asymm hlt1 hlt2)
          · exact False.elim (e₁.2.ne ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm))
      exact hedge_eq heq_pair
    rw [h1]
  have hinner (π₁ : Equiv.Perm (Fin n)) :
      expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
        (fun π₂ ↦ f (permuteGraph π₂ (permuteGraph π₁ G))) =
      expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦ f (permuteGraph π G)) := by
    simp_rw [hcomp, expectPMF_eq_sum, PMF.uniformOfFintype_apply]
    exact Equiv.sum_comp (Equiv.mulRight π₁) fun π ↦
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹).toReal * f (permuteGraph π G)
  simp_rw [hinner, expectPMF_const]

/-- Noise operator of a product Markov chain `M₁ * M₂` is composition `T₁ ∘ T₂`. -/
theorem noiseOp_mul {Ω : Type*} [Fintype Ω] (M₁ M₂ : MarkovChain Ω) (f : Ω → ℝ) :
    noiseOp (M₁ * M₂) f = noiseOp M₁ (noiseOp M₂ f) := by
  funext x
  rw [noiseOp_eq_stepOp, noiseOp_eq_stepOp, noiseOp_eq_stepOp, MarkovChain.stepOp_apply,
    ← expectPMF_eq_sum]
  change expectPMF ((M₁ x).bind M₂) f = _
  rw [expectPMF_bind, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [MarkovChain.stepOp_apply]
  rfl

/-- `permutedVertexResample n p` is reversible with respect to `erdosRenyi n`. -/
theorem permutedVertexResample_isReversible (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (permutedVertexResample n p hp0 hp1).IsReversible (erdosRenyi n) := by
  refine isReversible_of_innerPMF_noiseOp_symm fun f g ↦ ?_
  rw [permutedVertexResample_eq_mul, noiseOp_mul, noiseOp_mul]
  have hP := (permuteChain_isReversible n).sum_mul_stepOp_comm
  have hM := (vertexResample_isReversible n hp0 hp1).sum_mul_stepOp_comm
  have hPsym (a b : GraphBits n → ℝ) :
      innerPMF (erdosRenyi n) a (noiseOp (permuteChain n) b) =
        innerPMF (erdosRenyi n) (noiseOp (permuteChain n) a) b := by
    simpa [innerPMF_eq_expectPMF, expectPMF_eq_sum, noiseOp_eq_stepOp, mul_assoc] using hP a b
  have hMsym (a b : GraphBits n → ℝ) :
      innerPMF (erdosRenyi n) a (noiseOp (vertexResample n p hp0 hp1) b) =
        innerPMF (erdosRenyi n) (noiseOp (vertexResample n p hp0 hp1) a) b := by
    simpa [innerPMF_eq_expectPMF, expectPMF_eq_sum, noiseOp_eq_stepOp, mul_assoc] using hM a b
  rw [hPsym, hMsym, ← noiseOp_permuteChain_comm_vertexResample]

/-- `permutedVertexResample n p` is positive semidefinite on $L^2(G(n, 1/2))$. -/
theorem permutedVertexResample_psd (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : GraphBits n → ℝ) :
    0 ≤ innerPMF (erdosRenyi n) f (noiseOp (permutedVertexResample n p hp0 hp1) f) := by
  rw [permutedVertexResample_eq_mul, noiseOp_mul, ← noiseOp_permuteChain_idemp n (noiseOp _ f),
    noiseOp_permuteChain_comm_vertexResample]
  have hPsym (a b : GraphBits n → ℝ) :
      innerPMF (erdosRenyi n) a (noiseOp (permuteChain n) b) =
        innerPMF (erdosRenyi n) (noiseOp (permuteChain n) a) b := by
    simpa [innerPMF_eq_expectPMF, expectPMF_eq_sum, noiseOp_eq_stepOp, mul_assoc] using
      (permuteChain_isReversible n).sum_mul_stepOp_comm a b
  rw [hPsym]
  exact vertexResample_psd n hp0 hp1 (noiseOp (permuteChain n) f)

/-- Pushforward of `plantedClique n q` under `vertexResample n p` is `plantedClique n (p * q)`. -/
theorem markovPushforward_vertexResample_plantedClique (n : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    markovPushforward (vertexResample n p hp0 hp1) (plantedClique n q hq0 hq1) =
      plantedClique n (p * q) (mul_nonneg hp0 hq0)
        ((mul_le_of_le_one_left hq0 hp1).trans hq1) := by
  refine pmf_eq_of_expect_graphChi fun S ↦ ?_
  rw [expectPMF_markovPushforward, noiseOp_vertexResample_graphChi]
  have hsmul : expectPMF (plantedClique n q hq0 hq1)
        (p ^ (edgeVertices n S).card • graphChi n S) =
      p ^ (edgeVertices n S).card * expectPMF (plantedClique n q hq0 hq1) (graphChi n S) :=
    expectPMF_const_mul _ _ _
  rw [hsmul, expectPMF_plantedClique_graphChi, expectPMF_plantedClique_graphChi, mul_pow]

/-- `permuteChain n` fixes `plantedClique n q`. -/
theorem markovPushforward_permuteChain_plantedClique (n : ℕ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    markovPushforward (permuteChain n) (plantedClique n q hq0 hq1) =
      plantedClique n q hq0 hq1 := by
  refine pmf_eq_of_expect_graphChi fun S ↦ ?_
  rw [expectPMF_markovPushforward]
  have hP : noiseOp (permuteChain n) (graphChi n S) =
      fun G ↦ expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
        (fun π ↦ graphChi n (S.map (permuteEdgeEquiv π⁻¹).toEmbedding) G) := by
    funext G
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
    change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteGraph π G))
      (graphChi n S) = _
    rw [expectPMF_map]
    exact sum_congr rfl fun π _ ↦ by dsimp only; rw [graphChi_permuteGraph]
  rw [hP]
  have hswap : expectPMF (plantedClique n q hq0 hq1)
        (fun G ↦ expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
          (fun π ↦ graphChi n (S.map (permuteEdgeEquiv π⁻¹).toEmbedding) G)) =
      expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
        (fun π ↦ expectPMF (plantedClique n q hq0 hq1)
          (graphChi n (S.map (permuteEdgeEquiv π⁻¹).toEmbedding))) := by
    simp only [expectPMF_eq_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ ↦ sum_congr rfl fun G _ ↦ by ring
  rw [hswap]
  simp_rw [expectPMF_plantedClique_graphChi, card_edgeVertices_permuteEdge, expectPMF_const]

/-- Pushforward of `plantedClique n q` under `permutedVertexResample n p` is
`plantedClique n (p * q)` (`anti.tex:22`). -/
theorem markovPushforward_permutedVertexResample_plantedClique (n : ℕ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    markovPushforward (permutedVertexResample n p hp0 hp1) (plantedClique n q hq0 hq1) =
      plantedClique n (p * q) (mul_nonneg hp0 hq0)
        ((mul_le_of_le_one_left hq0 hp1).trans hq1) := by
  have hassoc : markovPushforward (permutedVertexResample n p hp0 hp1) (plantedClique n q hq0 hq1) =
      markovPushforward (vertexResample n p hp0 hp1)
        (markovPushforward (permuteChain n) (plantedClique n q hq0 hq1)) := by
    simp only [markovPushforward_eq_bind, permutedVertexResample_eq_mul]
    exact (PMF.bind_bind _ _ _).symm
  rw [hassoc, markovPushforward_permuteChain_plantedClique,
    markovPushforward_vertexResample_plantedClique]

end VertexResamplingProps

/-! ### Spectral Containment (`example:low-degree`,
  `fact:inclusion`) and Tractability of $\mathcal{F}_{\le d}$ -/

section SpectralContainmentAndTractability

/-- Every edge set $S$ has cardinality at most $\binom{|V(S)|}{2}$. -/
theorem card_le_choose_two_edgeVertices (n : ℕ) (S : Finset (Edge n)) :
    S.card ≤ (edgeVertices n S).card.choose 2 := by
  classical
  have hinj : Set.InjOn (fun e : Edge n ↦ ({e.1.1, e.1.2} : Finset (Fin n))) S := by
    intro e₁ _ e₂ _ heq
    dsimp only at heq
    apply Subtype.ext
    have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
    have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
    rcases mem_insert.mp h1 with h11 | h12
    · rcases mem_insert.mp h2 with h21 | h22
      · exfalso; exact e₁.2.ne (h11.trans h21.symm)
      · exact Prod.ext h11 (mem_singleton.mp h22)
    · rcases mem_insert.mp h2 with h21 | h22
      · exfalso
        have h12' := mem_singleton.mp h12
        have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2
        have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2
        rw [h12', h21] at hlt1
        exact lt_asymm hlt1 hlt2
      · exfalso; exact e₁.2.ne ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm)
  have hmaps : S.image (fun e : Edge n ↦ ({e.1.1, e.1.2} : Finset (Fin n))) ⊆
      (edgeVertices n S).powersetCard 2 := by
    intro s hs
    obtain ⟨e, heS, rfl⟩ := mem_image.mp hs
    refine mem_powersetCard.mpr ⟨?_, card_pair e.2.ne⟩
    intro v hv
    have hend := endpoints_mem_edgeVertices heS
    rcases mem_insert.mp hv with rfl | hv'
    · exact hend.1
    · rw [mem_singleton.mp hv']; exact hend.2
  calc S.card = (S.image (fun e : Edge n ↦ ({e.1.1, e.1.2} : Finset (Fin n)))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ ((edgeVertices n S).powersetCard 2).card := card_le_card hmaps
    _ = (edgeVertices n S).card.choose 2 := card_powersetCard 2 _

/-- **Second half of `example:low-degree` (`t2.tex:8`)**: for `vertexResample n p` ($0 < p < 1$)
and $k \in \mathbb{N}$ with $p^{k + 1} \le \varepsilon$, $\lambda_{|\cdot| > \varepsilon}(T_p)
\subseteq \mathcal{F}_{\le \binom{k}{2}}$. -/
theorem example_lowDegree_vertexResample (n k : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hk : p ^ (k + 1) ≤ ε) :
    eigenspaceAbsGt (vertexResample n p hp0.le hp1.le) ε ≤ lowDegreeGraphs n (k.choose 2) := by
  rw [eigenspaceAbsGt_eq_span, Submodule.span_le]
  rintro f ⟨μ, hμ, hf⟩
  have hvanish (S : Finset (Edge n)) (hS : k.choose 2 < S.card) :
      innerPMF (erdosRenyi n) f (graphChi n S) = 0 := by
    have hV : k + 1 ≤ (edgeVertices n S).card := by
      by_contra hlt
      push Not at hlt
      have hle : (edgeVertices n S).card ≤ k := Nat.lt_succ_iff.mp hlt
      have hch : (edgeVertices n S).card.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hle
      have := card_le_choose_two_edgeVertices n S
      omega
    have hpow : p ^ (edgeVertices n S).card ≤ ε :=
      (pow_le_pow_of_le_one hp0.le hp1.le hV).trans hk
    have hsym := (vertexResample_isReversible n hp0.le hp1.le).sum_mul_stepOp_comm f (graphChi n S)
    have h1 : innerPMF (erdosRenyi n) (noiseOp (vertexResample n p hp0.le hp1.le) f)
          (graphChi n S) =
        innerPMF (erdosRenyi n) f
          (noiseOp (vertexResample n p hp0.le hp1.le) (graphChi n S)) := by
      simpa [innerPMF_eq_expectPMF, expectPMF_eq_sum, noiseOp_eq_stepOp, mul_assoc] using hsym.symm
    rw [hf, noiseOp_vertexResample_graphChi] at h1
    have hL : innerPMF (erdosRenyi n) (μ • f) (graphChi n S) =
        μ * innerPMF (erdosRenyi n) f (graphChi n S) := innerPMF_const_mul_left _ _ _ _
    have hR : innerPMF (erdosRenyi n) f (p ^ (edgeVertices n S).card • graphChi n S) =
        p ^ (edgeVertices n S).card * innerPMF (erdosRenyi n) f (graphChi n S) :=
      innerPMF_const_mul_right _ _ _ _
    rw [hL, hR] at h1
    have hne : μ ≠ p ^ (edgeVertices n S).card := by
      intro heq
      have habs : |μ| = p ^ (edgeVertices n S).card := by
        rw [heq, abs_of_nonneg (pow_nonneg hp0.le _)]
      linarith
    by_contra hnz
    exact hne (mul_right_cancel₀ hnz h1)
  have hexp : f = ∑ S ∈ univ.filter (fun S : Finset (Edge n) ↦ S.card ≤ k.choose 2),
      innerPMF (erdosRenyi n) f (graphChi n S) • graphChi n S := by
    funext G
    rw [← sum_innerPMF_mul_graphChi n f G, Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.card ≤ k.choose 2
    · simp [hS]
    · simp [hS, hvanish S (not_le.mp hS)]
  rw [hexp]
  exact Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨S, (mem_filter.mp hS).2, rfl⟩)

/-- **Eigenspace inclusion for $M^{\mathrm{sym}}_p$** (`fact:inclusion`, `applications.tex:29-31`):
if $0 < p < 1$ and $p^{k + 1} \le \varepsilon$, then
$\lambda_{|\cdot| > \varepsilon}(T^{\mathrm{sym}}_p) \subseteq \mathcal{F}_{\le \binom{k}{2}}$. -/
theorem fact_inclusion_permutedVertexResample (n k : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hk : p ^ (k + 1) ≤ ε) :
    eigenspaceAbsGt (permutedVertexResample n p hp0.le hp1.le) ε ≤
      lowDegreeGraphs n (k.choose 2) := by
  rw [eigenspaceAbsGt_eq_span, Submodule.span_le]
  rintro f ⟨μ, hμ, hf⟩
  -- Any nonzero eigenvector of `T_perm ∘ T_p` with eigenvalue `|μ| > ε ≥ 0` is fixed by `T_perm`,
  -- hence is also an eigenvector of `T_p` with the same eigenvalue `μ`.
  have hμne : μ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hμ
    linarith [pow_pos hp0 (k + 1)]
  have hPf : noiseOp (permuteChain n) f = f := by
    have h1 := congrArg (noiseOp (permuteChain n)) hf
    rw [permutedVertexResample_eq_mul, noiseOp_mul, noiseOp_permuteChain_idemp,
      ← noiseOp_mul, ← permutedVertexResample_eq_mul, hf, map_smul] at h1
    have hsmul : μ • noiseOp (permuteChain n) f = μ • f := h1.symm
    exact smul_right_injective (GraphBits n → ℝ) hμne hsmul
  have hTf : noiseOp (vertexResample n p hp0.le hp1.le) f = μ • f := by
    rw [permutedVertexResample_eq_mul, noiseOp_mul, noiseOp_permuteChain_comm_vertexResample,
      hPf] at hf
    exact hf
  exact example_lowDegree_vertexResample n k hp0 hp1 hk (Submodule.subset_span ⟨μ, hμ, hTf⟩)

/-- Cardinality bound on edge subsets of size at most `d`:
$\#\{S \subseteq \mathrm{Edge}\ n \mid |S| \le d\} \le (n^2 + 1)^d$. -/
theorem card_edgeSubsets_le (n d : ℕ) :
    (univ.filter fun S : Finset (Edge n) ↦ S.card ≤ d).card ≤ (n ^ 2 + 1) ^ d := by
  classical
  have hcardE : Fintype.card (Edge n) ≤ n ^ 2 := by
    rw [card_edge]
    have : n.choose 2 ≤ n * n := by
      have h1 := Nat.choose_two_right n
      rw [h1]
      exact Nat.div_le_self _ 2 |>.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    simpa [sq] using this
  -- Inject `{S | |S| ≤ d}` into `Fin d → Option (Edge n)` by listing elements (or pad with `none`).
  let s := univ.filter fun S : Finset (Edge n) ↦ S.card ≤ d
  have hcardOpt : Fintype.card (Option (Edge n)) ≤ n ^ 2 + 1 := by
    rw [Fintype.card_option]
    omega
  have hmap : ∃ f : s → (Fin d → Option (Edge n)), Function.Injective f := by
    let toVec : s → (Fin d → Option (Edge n)) := fun ⟨S, hS⟩ j ↦
      S.toList[j.val]?
    refine ⟨toVec, fun ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq ↦ ?_⟩
    apply Subtype.ext
    ext e
    have hmem (S : Finset (Edge n)) (hS : S.card ≤ d) :
        e ∈ S ↔ ∃ j : Fin d, S.toList[j.val]? = some e := by
      rw [← Finset.mem_toList, List.mem_iff_getElem?]
      constructor
      · rintro ⟨i, hi⟩
        have hlt : i < S.toList.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hi
          simp at hi
        rw [Finset.length_toList] at hlt
        exact ⟨⟨i, lt_of_lt_of_le hlt hS⟩, hi⟩
      · rintro ⟨j, hj⟩
        exact ⟨j.val, hj⟩
    rw [hmem S₁ (mem_filter.mp hS₁).2, hmem S₂ (mem_filter.mp hS₂).2]
    have hpt (j : Fin d) : S₁.toList[j.val]? = S₂.toList[j.val]? := congrFun heq j
    simp_rw [hpt]
  obtain ⟨f, hf⟩ := hmap
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Fin d → Option (Edge n)) := Fintype.card_le_of_injective f hf
    _ = (Fintype.card (Option (Edge n))) ^ d := by simp
    _ ≤ (n ^ 2 + 1) ^ d := Nat.pow_le_pow_left hcardOpt d

/-- Explicit `TractableBasis` for $\mathcal{F}_{\le d}$ over $G(n, 1/2)$ with tractability
parameter $q = (n^2 + 1)^d$ (`t2.tex:22`). -/
noncomputable def tractableBasis_lowDegreeGraphs (n d : ℕ) :
    TractableBasis (erdosRenyi n) (lowDegreeGraphs n d) (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) := by
  classical
  let nonEmptySet : Finset (Finset (Edge n)) :=
    univ.filter fun S : Finset (Edge n) ↦ 0 < S.card ∧ S.card ≤ d
  let ℓ := nonEmptySet.card
  let e : Fin ℓ ≃ nonEmptySet :=
    ((Fintype.equivFin nonEmptySet).trans (finCongr (Fintype.card_coe nonEmptySet))).symm
  let basisIdx : Fin (ℓ + 1) → Finset (Edge n) := Fin.cases ∅ (fun i ↦ (e i).1)
  have hbij : Function.Injective basisIdx := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        have hpos : 0 < (e j').1.card := (mem_filter.mp (e j').2).2.1
        simp only [basisIdx, Fin.cases_zero, Fin.cases_succ] at hij
        rw [← hij] at hpos
        simp at hpos
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        have hpos : 0 < (e i').1.card := (mem_filter.mp (e i').2).2.1
        simp only [basisIdx, Fin.cases_zero, Fin.cases_succ] at hij
        rw [hij] at hpos
        simp at hpos
      | succ j' =>
        simp only [basisIdx, Fin.cases_succ] at hij
        exact congrArg Fin.succ (e.injective (Subtype.ext hij))
  have hℓ_le : (ℓ + 1 : ℕ) ≤ (n ^ 2 + 1) ^ d := by
    have hdisj : Disjoint ({∅} : Finset (Finset (Edge n))) nonEmptySet := by
      rw [disjoint_singleton_left]
      intro h; exact absurd (mem_filter.mp h).2.1 (by simp)
    have hsub : ({∅} : Finset (Finset (Edge n))) ∪ nonEmptySet ⊆
        univ.filter fun S : Finset (Edge n) ↦ S.card ≤ d := by
      intro S hS
      rcases mem_union.mp hS with h0 | hne
      · rw [mem_singleton.mp h0]; simp
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hne).2.2⟩
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_singleton, add_comm] at hcard
    exact hcard.trans (card_edgeSubsets_le n d)
  refine
    { dim := ℓ
      dim_le := by
        have h1 : ℓ ≤ (n ^ 2 + 1) ^ d := Nat.le_of_succ_le hℓ_le
        exact_mod_cast h1
      basis := fun j ↦ graphChi n (basisIdx j)
      basis_zero := by funext G; simp [basisIdx]
      orthonormal := ⟨fun i ↦ by rw [innerPMF_erdosRenyi_graphChi]; simp,
        fun i j hij ↦ by
          rw [innerPMF_erdosRenyi_graphChi]
          have : basisIdx i ≠ basisIdx j := fun heq ↦ hij (hbij heq)
          simp [this]⟩
      span_eq := by
        rw [lowDegreeGraphs_eq_span]
        congr 1
        ext f
        simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, rfl⟩
          refine ⟨basisIdx j, ?_, rfl⟩
          cases j using Fin.cases with
          | zero => simp [basisIdx]
          | succ j' => exact (mem_filter.mp (e j').2).2.2
        · rintro ⟨S, hS, rfl⟩
          rcases Nat.eq_zero_or_pos S.card with h0 | hpos
          · have hSe : S = ∅ := card_eq_zero.mp h0
            exact ⟨0, by simp [basisIdx, hSe]⟩
          · have hmem : S ∈ nonEmptySet := mem_filter.mpr ⟨mem_univ _, hpos, hS⟩
            exact ⟨(e.symm ⟨S, hmem⟩).succ, by simp [basisIdx]⟩
      smooth := fun f hf ↦ by
        have hspan_eq' : Submodule.span ℝ (Set.range fun j ↦ graphChi n (basisIdx j)) =
            lowDegreeGraphs n d := by
          rw [lowDegreeGraphs_eq_span]
          congr 1
          ext g
          simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, rfl⟩
            refine ⟨basisIdx j, ?_, rfl⟩
            cases j using Fin.cases with
            | zero => simp [basisIdx]
            | succ j' => exact (mem_filter.mp (e j').2).2.2
          · rintro ⟨S, hS, rfl⟩
            rcases Nat.eq_zero_or_pos S.card with h0 | hpos
            · exact ⟨0, by simp [basisIdx, card_eq_zero.mp h0]⟩
            · exact ⟨(e.symm ⟨S, mem_filter.mpr ⟨mem_univ _, hpos, hS⟩⟩).succ,
                by simp [basisIdx]⟩
        have hexp_gen : ∀ g ∈ Submodule.span ℝ (Set.range fun j ↦ graphChi n (basisIdx j)),
            ∀ G : GraphBits n, g G = ∑ j : Fin (ℓ + 1),
              innerPMF (erdosRenyi n) g (graphChi n (basisIdx j)) * graphChi n (basisIdx j) G := by
          intro g hg
          induction hg using Submodule.span_induction with
          | mem h hh =>
            intro G
            obtain ⟨k, rfl⟩ := hh
            rw [Finset.sum_eq_single k]
            · rw [innerPMF_erdosRenyi_graphChi]; simp
            · intro j _ hjk
              rw [innerPMF_erdosRenyi_graphChi]
              have : basisIdx k ≠ basisIdx j := fun heq ↦ hjk (hbij heq).symm
              simp [this]
            · intro h; exact False.elim (h (mem_univ k))
          | zero => intro G; simp [innerPMF_eq_expectPMF]
          | add g₁ g₂ _ _ ih₁ ih₂ =>
            intro G
            rw [Pi.add_apply, ih₁ G, ih₂ G, ← sum_add_distrib]
            refine sum_congr rfl fun j _ ↦ ?_
            have hadd : innerPMF (erdosRenyi n) (g₁ + g₂) (graphChi n (basisIdx j)) =
                innerPMF (erdosRenyi n) g₁ (graphChi n (basisIdx j)) +
                  innerPMF (erdosRenyi n) g₂ (graphChi n (basisIdx j)) :=
              innerPMF_add_left _ _ _ _
            rw [hadd, add_mul]
          | smul c g _ ih =>
            intro G
            rw [Pi.smul_apply, smul_eq_mul, ih G, mul_sum]
            refine sum_congr rfl fun j _ ↦ ?_
            have hsm : innerPMF (erdosRenyi n) (c • g) (graphChi n (basisIdx j)) =
                c * innerPMF (erdosRenyi n) g (graphChi n (basisIdx j)) :=
              innerPMF_const_mul_left _ _ _ _
            rw [hsm, mul_assoc]
        have hexp (G : GraphBits n) :
            f G = ∑ j : Fin (ℓ + 1),
              innerPMF (erdosRenyi n) f (graphChi n (basisIdx j)) * graphChi n (basisIdx j) G :=
          hexp_gen f (hspan_eq' ▸ hf) G
        have hparseval : ∑ j : Fin (ℓ + 1),
            innerPMF (erdosRenyi n) f (graphChi n (basisIdx j)) ^ 2 =
            l2NormPMF (erdosRenyi n) f ^ 2 := by
          rw [l2NormPMF_sq]
          have horth : IsOrthonormalPMF (erdosRenyi n) (fun j ↦ graphChi n (basisIdx j)) :=
            ⟨fun i ↦ by rw [innerPMF_erdosRenyi_graphChi]; simp,
              fun i j hij ↦ by
                rw [innerPMF_erdosRenyi_graphChi]
                have : basisIdx i ≠ basisIdx j := fun heq ↦ hij (hbij heq)
                simp [this]⟩
          have hproj : projOntoBasis (erdosRenyi n) (fun j ↦ graphChi n (basisIdx j)) f = f :=
            funext fun G ↦ (hexp G).symm
          have hsq := expectPMF_sq_projOntoBasis horth f
          rw [hproj] at hsq
          exact hsq.symm
        rw [lInfNorm_le_iff (mul_nonneg (by positivity) (l2NormPMF_nonneg _ f))]
        intro G
        rw [hexp G]
        have hchi_abs (j : Fin (ℓ + 1)) : |graphChi n (basisIdx j) G| = 1 := by
          rw [graphChi_eq_prod, Finset.abs_prod]
          exact prod_eq_one fun e _ ↦ abs_signOfBool _
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (ℓ + 1)))
          (fun j ↦ |innerPMF (erdosRenyi n) f (graphChi n (basisIdx j))|) (fun _ ↦ (1 : ℝ))
        have hsq : |∑ j : Fin (ℓ + 1),
              innerPMF (erdosRenyi n) f (graphChi n (basisIdx j)) *
                graphChi n (basisIdx j) G| ^ 2 ≤
            ((ℓ + 1 : ℕ) : ℝ) * l2NormPMF (erdosRenyi n) f ^ 2 := by
          have habs : |∑ j : Fin (ℓ + 1),
                innerPMF (erdosRenyi n) f (graphChi n (basisIdx j)) *
                  graphChi n (basisIdx j) G| ≤
              ∑ j : Fin (ℓ + 1), |innerPMF (erdosRenyi n) f (graphChi n (basisIdx j))| * 1 := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, hchi_abs j]
          calc _ ≤ (∑ j : Fin (ℓ + 1),
                |innerPMF (erdosRenyi n) f (graphChi n (basisIdx j))| * 1) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ ≤ (∑ j : Fin (ℓ + 1),
                  |innerPMF (erdosRenyi n) f (graphChi n (basisIdx j))| ^ 2) *
                (∑ _j : Fin (ℓ + 1), (1 : ℝ) ^ 2) := hcs
            _ = l2NormPMF (erdosRenyi n) f ^ 2 * ((ℓ + 1 : ℕ) : ℝ) := by
                simp only [sq_abs, hparseval, one_pow, sum_const, card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one]
            _ = ((ℓ + 1 : ℕ) : ℝ) * l2NormPMF (erdosRenyi n) f ^ 2 := mul_comm _ _
        have hle_q : ((ℓ + 1 : ℕ) : ℝ) ≤ (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) ^ 2 := by
          have h1 : ((ℓ + 1 : ℕ) : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hℓ_le
          have hge1 : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) ^ d := by
            have : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n ^ 2)
            exact one_le_pow₀ this
          nlinarith
        refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (l2NormPMF_nonneg _ f))
        rw [mul_pow]
        exact hsq.trans (mul_le_mul_of_nonneg_right hle_q (sq_nonneg _)) }

end SpectralContainmentAndTractability

end Papers.arxiv_2505_01990
