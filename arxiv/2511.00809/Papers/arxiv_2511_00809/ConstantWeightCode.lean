module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "An
   Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect
   to Weighted Hamming Metric", arXiv:2511.00809 (v1), https://arxiv.org/abs/2511.00809.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00809.ExtensionProperty

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Constant Weight Codes in Weighted Hamming Metric (`arXiv:2511.00809v1`, Section 2.3 & Section 3)

This module formalizes Proposition 2.2, Theorem 2.4, and Remark 2.2 from Yang Xu, Haibin Kan,
and Guangyue Han, *"An Elementary Approach to MacWilliams Extension Property and Constant Weight
Code with Respect to Weighted Hamming Metric"* (`arXiv:2511.00809v1`):

1. **Proposition 2.2 (Subspace-weight characterization of constant weight codes, Section 2.3, p. 4
   & Section 3, p. 6)**:
   * `IsConstantWeightCode.subspaceWt_eq_of_finrank_eq`: if $C \le_{\mathbb{F}} \mathbf{H}$ is a
     constant weight code, then $\mathrm{Wt}(D) = \mathrm{Wt}(Q)$ for all $D, Q \le_{\mathbb{F}} C$
     with $\dim_{\mathbb{F}}(Q) = \dim_{\mathbb{F}}(D)$.
   * `isConstantWeightCode_of_subspaceWt_eq_of_finrank_eq`: conversely, if there exists
     $m \in \{1, \dots, k-1\}$ such that all $m$-dimensional $\mathbb{F}$-subspaces of $C$ have
     the same $\omega$-weight, then $C$ is a constant weight code.
2. **Theorem 2.4 (Generator-matrix characterization of constant weight codes, Equations 2.10–2.12
   and Equations 3.3–3.4, Section 2.3, p. 4 & Section 3, p. 6)**:
   * `subspaceWt_generatedBy_subspace_eq` (Equation 3.3) and
     `sum_omega_colMap_mem_subspace_eq` (Equation 3.4).
   * `isConstantWeightCode_iff_exists_sum_colMap_mem_line_eq` (Theorem 2.4(1), Equation 2.10) and
     `subspaceWt_eq_of_sum_colMap_mem_line_eq` (Theorem 2.4(1), Equation 2.11).
   * `isConstantWeightCode_of_card_colMap_mem_line_weight_eq` and
     `card_colMap_mem_line_weight_eq_of_isConstantWeightCode` (Theorem 2.4(2), Equation 2.12).
3. **Remark 2.2 (Recovery of `[5, Theorem 1]` and Bonisoli's theorem at $\omega \equiv 1$,
   Section 2.3, p. 4)**:
   * `IsEquidistantCode.ncard_subcodeSupport_eq_of_finrank_eq` and
     `exists_isEquidistantCode_of_ncard_subcodeSupport_eq`: `[5, Theorem 1]` via Proposition 2.2.
   * `card_colMap_mem_line_eq_const_of_isEquidistantCode`,
     `exists_isMonomialEquivalent_replicatedSimplexCode_of_isEquidistantCode`,
     `mem_replicatedSimplexCode_iff_exists_mem_euclideanDual_projectiveHammingCode`,
     `isMonomialEquivalent_replicatedSimplexCode_one_zero_dual_projectiveHammingCode`, and
     `isEquidistantCode_of_isMonomialEquivalent_replicatedSimplexCode`: Bonisoli's theorem via
     Theorem 2.4(2) and Equation (2.11).
-/

public section

namespace Papers.arxiv_2511_00809

open Finset Function Matrix Submodule TauCeti

/-! ### Linear automorphism helpers for subspaces of equal dimension -/

section SubspaceAutomorphismHelpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Given two subspaces $D, Q \le V$ of equal dimension in a finite-dimensional vector space $V$,
there exists a linear automorphism $f \in \mathrm{Aut}_{\mathbb{F}}(V)$ carrying $D$ onto $Q$
($f[D] = Q$). -/
theorem exists_linearEquiv_map_eq_of_finrank_eq (D Q : Submodule F V)
    (hdim : Module.finrank F D = Module.finrank F Q) :
    ∃ f : V ≃ₗ[F] V, D.map (f : V →ₗ[F] V) = Q := by
  obtain ⟨D', hD'⟩ := Submodule.exists_isCompl D
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl Q
  have hdim_compl : Module.finrank F D' = Module.finrank F Q' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hD'
    have h2 := Submodule.finrank_add_eq_of_isCompl hQ'
    omega
  let e₁ : D ≃ₗ[F] Q := LinearEquiv.ofFinrankEq D Q hdim
  let e₂ : D' ≃ₗ[F] Q' := LinearEquiv.ofFinrankEq D' Q' hdim_compl
  let pD : (D × D') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl D D' hD'
  let pQ : (Q × Q') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl Q Q' hQ'
  have hpD (a : D) : pD (a, 0) = (a : V) := by
    change (a : V) + ((0 : D') : V) = (a : V)
    simp
  have hpQ (a : Q) : pQ (a, 0) = (a : V) := by
    change (a : V) + ((0 : Q') : V) = (a : V)
    simp
  let f : V ≃ₗ[F] V := pD.symm.trans ((e₁.prodCongr e₂).trans pQ)
  have hf_on_D (a : D) : f (a : V) = (e₁ a : V) := by
    have ha : (a : V) = pD (a, 0) := (hpD a).symm
    conv_lhs => rw [ha]
    have hsymm : pD.symm (pD (a, 0)) = (a, 0) := pD.symm_apply_apply (a, 0)
    change pQ ((e₁.prodCongr e₂) (pD.symm (pD (a, 0)))) = (e₁ a : V)
    rw [hsymm]
    change pQ (e₁ a, e₂ 0) = (e₁ a : V)
    rw [map_zero, hpQ]
  refine ⟨f, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hxD, rfl⟩
    rw [LinearEquiv.coe_coe, hf_on_D ⟨x, hxD⟩]
    exact (e₁ ⟨x, hxD⟩).2
  · intro hyQ
    let a : D := e₁.symm ⟨y, hyQ⟩
    refine ⟨(a : V), a.2, ?_⟩
    rw [LinearEquiv.coe_coe, hf_on_D a]
    simp [a]

/-- Given two nonzero vectors $\alpha, \beta \in V \setminus \{0\}$ in a finite-dimensional vector
space $V$, there exists a linear automorphism $f \in \mathrm{Aut}_{\mathbb{F}}(V)$ such that
$f(\alpha) = \beta$. -/
theorem exists_linearEquiv_apply_eq {α β : V} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ f : V ≃ₗ[F] V, f α = β := by
  have hdim : Module.finrank F (F ∙ α) = Module.finrank F (F ∙ β) := by
    rw [finrank_span_singleton hα, finrank_span_singleton hβ]
  obtain ⟨f₀, hf₀⟩ := exists_linearEquiv_map_eq_of_finrank_eq (F ∙ α) (F ∙ β) hdim
  have hmem : f₀ α ∈ (F ∙ β) := by
    rw [← hf₀]
    exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self α)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hα (f₀.injective (by rw [← hc, map_zero]))
  let scale : V ≃ₗ[F] V :=
    LinearEquiv.smulOfNeZero F V c⁻¹ (inv_ne_zero hc_ne)
  refine ⟨f₀.trans scale, ?_⟩
  change c⁻¹ • f₀ α = β
  rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

end SubspaceAutomorphismHelpers

/-! ### Proposition 2.2: Subspace-weight characterization of constant weight codes -/

section Proposition2_2

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- **Proposition 2.2 (Forward direction, Section 2.3, p. 4 & Section 3, p. 6)**:
If $C \le_{\mathbb{F}} \mathbf{H}$ is a constant weight code with respect to $\omega$, then
$\mathrm{Wt}(D) = \mathrm{Wt}(Q)$ for all $D, Q \le_{\mathbb{F}} C$ with
$\dim_{\mathbb{F}}(Q) = \dim_{\mathbb{F}}(D)$. -/
theorem IsConstantWeightCode.subspaceWt_eq_of_finrank_eq [Finite F]
    {ω : Ω → ℝ} {C : LinearCode F Ω} (hC : IsConstantWeightCode ω C)
    {D Q : LinearCode F Ω} (hDC : D ≤ C) (hQC : Q ≤ C)
    (hdim : Module.finrank F Q = Module.finrank F D) :
    subspaceWt ω D = subspaceWt ω Q := by
  cases nonempty_fintype F
  let D' : Submodule F C := D.comap C.subtype
  let Q' : Submodule F C := Q.comap C.subtype
  have hD_map : D'.map C.subtype = D := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDC]
  have hQ_map : Q'.map C.subtype = Q := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hQC]
  have hdim' : Module.finrank F D' = Module.finrank F Q' := by
    rw [(Submodule.comapSubtypeEquivOfLe hDC).finrank_eq,
      (Submodule.comapSubtypeEquivOfLe hQC).finrank_eq, hdim]
  obtain ⟨f, hf⟩ := exists_linearEquiv_map_eq_of_finrank_eq D' Q' hdim'
  have hloc : LocallyEquivalent ω C.subtype (C.subtype.comp (f : C →ₗ[F] C)) := by
    intro α
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · have hfα0 : (f α : Ω → F) ≠ 0 := by
        intro h0
        apply hα0
        exact f.injective (Subtype.ext (by simpa using h0))
      have hα0' : (α : Ω → F) ≠ 0 := fun h0 ↦ hα0 (Subtype.ext h0)
      exact hC (α : Ω → F) α.2 hα0' (f α : Ω → F) (f α).2 hfα0
  have hwt_eq := hloc.subspaceWt_map_eq D'
  rw [hD_map, Submodule.map_comp, hf, hQ_map] at hwt_eq
  exact hwt_eq

/-- **Proposition 2.2 (Converse direction, Section 2.3, p. 4 & Section 3, p. 6)**:
Let $C \le_{\mathbb{F}} \mathbf{H}$ with $\dim_{\mathbb{F}}(C) = k \ge 1$. If there exists
$m \in \{1, \dots, k-1\}$ such that all the $m$-dimensional $\mathbb{F}$-subspaces of $C$ have the
same $\omega$-weight, then $C$ is a constant weight code. -/
theorem isConstantWeightCode_of_subspaceWt_eq_of_finrank_eq [Finite F]
    {ω : Ω → ℝ} {C : LinearCode F Ω} {k m : ℕ} (hk : Module.finrank F C = k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (hsub : ∀ D Q : LinearCode F Ω, D ≤ C → Q ≤ C →
      Module.finrank F D = m → Module.finrank F Q = m →
        subspaceWt ω D = subspaceWt ω Q) :
    IsConstantWeightCode ω C := by
  cases nonempty_fintype F
  intro α hα hα0 β hβ hβ0
  let α' : C := ⟨α, hα⟩
  let β' : C := ⟨β, hβ⟩
  have hα'0 : α' ≠ 0 := fun h ↦ hα0 (congrArg Subtype.val h)
  have hβ'0 : β' ≠ 0 := fun h ↦ hβ0 (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := exists_linearEquiv_apply_eq (F := F) hα'0 hβ'0
  have hloc : LocallyEquivalent ω C.subtype (C.subtype.comp (f : C →ₗ[F] C)) := by
    refine locallyEquivalent_of_subspaceWt_map_eq hk hm1 hmk ?_
    intro D' hD'
    let D : LinearCode F Ω := D'.map C.subtype
    let Q : LinearCode F Ω := (D'.map (f : C →ₗ[F] C)).map C.subtype
    have hDC : D ≤ C := Submodule.map_subtype_le C D'
    have hQC : Q ≤ C := Submodule.map_subtype_le C (D'.map (f : C →ₗ[F] C))
    have hdimD' : Module.finrank F D = m := by
      rw [← hD']
      exact (Submodule.equivMapOfInjective C.subtype C.injective_subtype D').symm.finrank_eq
    have hdimQ : Module.finrank F Q = m := by
      rw [← hD', (f.submoduleMap D').finrank_eq]
      exact (Submodule.equivMapOfInjective C.subtype C.injective_subtype
        (D'.map (f : C →ₗ[F] C))).symm.finrank_eq
    rw [Submodule.map_comp]
    exact hsub D Q hDC hQC hdimD' hdimQ
  have hαβ := hloc α'
  have hf_val : (C.subtype.comp (f : C →ₗ[F] C)) α' = β := by
    simp [LinearMap.comp_apply, hf, β']
  simpa [hf_val, α'] using hαβ

end Proposition2_2

/-! ### Theorem 2.4: Generator-matrix characterization of constant weight codes -/

section GeneratorBasis

variable {F Ω : Type*} [Field F]

/-- A $k$-row generator matrix of a $k$-dimensional linear code has linearly independent rows. -/
theorem linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq {k : ℕ} {C : LinearCode F Ω}
    {G : Matrix (Fin k) Ω F} (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G) :
    LinearIndependent F G.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change k = Module.finrank F (Submodule.span F (Set.range G.row))
  rw [← Matrix.generatedBy_eq_span_rows, (LinearCode.isGeneratorMatrix_def C G).mp hG, hC]

/-- Given a generator matrix $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ of a code
$C \le_{\mathbb{F}} \mathbf{H}$ with $\dim_{\mathbb{F}}(C) = k$, vector-matrix multiplication
$\gamma \mapsto \gamma G$ defines an $\mathbb{F}$-linear equivalence
$\mathbb{F}^k \simeq_{\mathbb{F}} C$, hence an $\mathbb{F}$-basis of $C$ whose coordinate
representation is $G$ (reusing `TauCeti.LinearCode.IsGeneratorMatrix.basis`). -/
noncomputable def basisOfIsGeneratorMatrix {k : ℕ} {C : LinearCode F Ω}
    {G : Matrix (Fin k) Ω F} (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G) :
    Module.Basis (Fin k) F C :=
  hG.basis (linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hC hG)

theorem subtype_basisOfIsGeneratorMatrix_equivFun_symm {k : ℕ} {C : LinearCode F Ω}
    {G : Matrix (Fin k) Ω F} (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    (γ : Fin k → F) :
    C.subtype ((basisOfIsGeneratorMatrix hC hG).equivFun.symm γ) = γ ᵥ* G := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  ext i
  simp only [Finset.sum_apply, LinearMap.map_smul, Submodule.coe_subtype, Pi.smul_apply,
    smul_eq_mul, basisOfIsGeneratorMatrix, TauCeti.LinearCode.IsGeneratorMatrix.coe_basis_apply,
    Matrix.row_apply', Matrix.vecMul, dotProduct]

/-- If two subsets $S_1, S_2 \subseteq \Omega$ have the same number of elements of weight $b$ for
every $b \in \mathbb{R}$, then $\sum_{i \in S_1} \omega(i) = \sum_{j \in S_2} \omega(j)$. -/
private theorem sum_eq_of_card_filter_weight_eq (ω : Ω → ℝ) (S₁ S₂ : Finset Ω)
    (hcard : ∀ b : ℝ,
      (@Finset.filter Ω (fun i ↦ ω i = b) (Classical.decPred _) S₁).card =
        (@Finset.filter Ω (fun j ↦ ω j = b) (Classical.decPred _) S₂).card) :
    ∑ i ∈ S₁, ω i = ∑ j ∈ S₂, ω j := by
  classical
  have h1 :=
    (Finset.sum_fiberwise_of_maps_to (s := S₁) (t := S₁.image ω ∪ S₂.image ω) (g := ω)
      (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem ω hi)) ω).symm
  have h2 :=
    (Finset.sum_fiberwise_of_maps_to (s := S₂) (t := S₁.image ω ∪ S₂.image ω) (g := ω)
      (fun i hi ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem ω hi)) ω).symm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hs1 :
      (∑ i ∈ S₁.filter (fun i ↦ ω i = b), ω i) =
        ((S₁.filter (fun i ↦ ω i = b)).card : ℝ) * b := by
    rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
      Finset.sum_const, nsmul_eq_mul]
  have hs2 :
      (∑ j ∈ S₂.filter (fun j ↦ ω j = b), ω j) =
        ((S₂.filter (fun j ↦ ω j = b)).card : ℝ) * b := by
    rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2),
      Finset.sum_const, nsmul_eq_mul]
  rw [hs1, hs2]
  have hc := hcard b
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable] at hc
  rw [hc]

end GeneratorBasis

section Theorem2_4

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- **Section 3, Proof of Theorem 2.4(1) (p. 6)**:
For a generator matrix $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ of $C$ with column map $\tau$,
$\chi(C) = \{i \in \Omega \mid \tau(i) \neq 0\}$. -/
theorem mem_subspaceChi_iff_colMap_ne_zero {k : ℕ} {C : LinearCode F Ω}
    {G : Matrix (Fin k) Ω F} (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    (i : Ω) :
    i ∈ subspaceChi C ↔ colMap G i ≠ 0 := by
  let b := basisOfIsGeneratorMatrix hC hG
  have htop : (⊤ : Submodule F C).map C.subtype = C := by
    ext x
    simp
  rw [← htop]
  exact mem_subspaceChi_top_map_iff_colMap_ne_zero b C.subtype G
    (subtype_basisOfIsGeneratorMatrix_equivFun_symm hC hG) i

/-- **Equation (3.3) (Section 3, Proof of Theorem 2.4(1), p. 6)**:
For $B \le_{\mathbb{F}} \mathbb{F}^k$ and $D = \{\gamma G \mid \gamma \in B\} =
B.\mathrm{map}\, G.\mathrm{vecMulLinear}$,
$$\mathrm{Wt}(D) = \left(\sum_{i \in \chi(C)} \omega(i)\right) -
  \left(\sum_{i \in \chi(C),\ \tau(i) \in B^\perp} \omega(i)\right).$$ -/
theorem subspaceWt_generatedBy_subspace_eq (ω : Ω → ℝ) {k : ℕ} {C : LinearCode F Ω}
    {G : Matrix (Fin k) Ω F} (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    (B : Submodule F (Fin k → F))
    [DecidablePred (fun i : Ω ↦ colMap G i ∈ orthogonalSubspace (B : Set (Fin k → F)))] :
    subspaceWt ω (B.map G.vecMulLinear) =
      subspaceWt ω C -
        ∑ i ∈ (subspaceChi C).filter
            (fun i ↦ colMap G i ∈ orthogonalSubspace (B : Set (Fin k → F))),
          ω i := by
  let b := basisOfIsGeneratorMatrix hC hG
  have htop : (⊤ : Submodule F C).map C.subtype = C := by
    ext x
    simp
  have hB_map :
      (B.map (b.equivFun.symm : (Fin k → F) →ₗ[F] C)).map C.subtype =
        B.map G.vecMulLinear := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨γ, hγB, rfl⟩, rfl⟩
      refine ⟨γ, hγB, ?_⟩
      rw [Matrix.vecMulLinear_apply,
        ← subtype_basisOfIsGeneratorMatrix_equivFun_symm hC hG γ]
    · rintro ⟨γ, hγB, rfl⟩
      refine ⟨b.equivFun.symm γ, ⟨γ, hγB, rfl⟩, ?_⟩
      rw [subtype_basisOfIsGeneratorMatrix_equivFun_symm hC hG γ,
        Matrix.vecMulLinear_apply]
  have h :=
    subspaceWt_map_basis_subspace_eq ω b C.subtype G
      (subtype_basisOfIsGeneratorMatrix_equivFun_symm hC hG) B
  rw [hB_map, htop] at h
  exact h

/-- **Equation (3.4) (Section 3, Proof of Theorem 2.4(1), p. 6)**:
Suppose Equation (2.10) holds with constant $\sigma \in \mathbb{R}$. Then for any subspace
$U \le_{\mathbb{F}} \mathbb{F}^{[k]}$,
$$\sum_{i \in \chi(C),\ \tau(i) \in U} \omega(i) =
  \sum_{\substack{I \le_{\mathbb{F}} U \\ \dim_{\mathbb{F}}(I) = 1}}
    \sum_{i \in \chi(C),\ \tau(i) \in I} \omega(i) =
  \frac{(|U| - 1)\sigma}{q - 1}.$$ -/
theorem sum_omega_colMap_mem_subspace_eq [Fintype F] (ω : Ω → ℝ) {k : ℕ}
    {C : LinearCode F Ω} {G : Matrix (Fin k) Ω F}
    (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    {σ : ℝ}
    (h210 : ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
      ∑ i ∈ (@Finset.filter Ω (fun i ↦ colMap G i ∈ I) (Classical.decPred _) (subspaceChi C)),
        ω i = σ)
    (U : Submodule F (Fin k → F)) [Fintype U]
    [DecidablePred (fun i : Ω ↦ colMap G i ∈ U)] :
    (∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ U), ω i) =
      ((Fintype.card U : ℝ) - 1) * σ / ((Fintype.card F : ℝ) - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  let S_U := (subspaceChi C).filter (fun i ↦ colMap G i ∈ U)
  let lines_U :=
    Finset.univ.filter (fun I : Submodule F (Fin k → F) ↦ I ≤ U ∧ Module.finrank F I = 1)
  have hpart :
      (∑ i ∈ S_U, ω i) =
        ∑ I ∈ lines_U, ∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I), ω i := by
    have hsub (I : Submodule F (Fin k → F)) (hIU : I ≤ U) :
        (subspaceChi C).filter (fun i ↦ colMap G i ∈ I) =
          S_U.filter (fun i ↦ colMap G i ∈ I) := by
      ext i
      simp only [S_U, Finset.mem_filter, and_assoc, and_congr_right_iff]
      intro _
      exact ⟨fun h ↦ ⟨hIU h, h⟩, fun h ↦ h.2⟩
    have hrhs :
        (∑ I ∈ lines_U, ∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I), ω i) =
          ∑ I ∈ lines_U, ∑ i ∈ S_U.filter (fun i ↦ colMap G i ∈ I), ω i := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.mem_filter] at hI
      rw [hsub I hI.2.1]
    rw [hrhs]
    calc
      (∑ i ∈ S_U, ω i)
        = ∑ i ∈ S_U, ∑ I ∈ lines_U.filter (fun I ↦ colMap G i ∈ I), ω i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [S_U, Finset.mem_filter] at hi
            have hne : colMap G i ≠ 0 :=
              (mem_subspaceChi_iff_colMap_ne_zero hC hG i).mp hi.1
            have huniq : lines_U.filter (fun I ↦ colMap G i ∈ I) = {F ∙ colMap G i} := by
              ext I
              simp only [lines_U, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton]
              constructor
              · rintro ⟨⟨_, hdimI⟩, hmem⟩
                have hle : (F ∙ colMap G i) ≤ I := by
                  rwa [Submodule.span_singleton_le_iff_mem]
                exact (Submodule.eq_of_le_of_finrank_eq hle
                  (by rw [finrank_span_singleton hne, hdimI])).symm
              · rintro rfl
                exact ⟨⟨(Submodule.span_singleton_le_iff_mem _ _).mpr hi.2,
                  finrank_span_singleton hne⟩,
                  Submodule.mem_span_singleton_self _⟩
            rw [huniq, Finset.sum_singleton]
      _ = ∑ i ∈ S_U, ∑ I ∈ lines_U, if colMap G i ∈ I then ω i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
      _ = ∑ I ∈ lines_U, ∑ i ∈ S_U, if colMap G i ∈ I then ω i else 0 := Finset.sum_comm
      _ = ∑ I ∈ lines_U, ∑ i ∈ S_U.filter (fun i ↦ colMap G i ∈ I), ω i := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [← Finset.sum_filter]
  rw [hpart]
  have hconst :
      (∑ I ∈ lines_U, ∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I), ω i) =
        (lines_U.card : ℝ) * σ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [Finset.mem_filter] at hI
    have h := h210 I hI.2.2
    rwa [Finset.filter_congr_decidable] at h
  rw [hconst]
  have hcard_lines :
      lines_U.card = qBinom (Fintype.card F) (Module.finrank F U) 1 :=
    Submodule.card_le_and_finrank_eq U 1
  have hqbinom_rel := qBinom_one_right_mul_sub_one (Fintype.card F) (Module.finrank F U)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_sub_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card F)
    linarith
  have hcard_U : Fintype.card U = Fintype.card F ^ Module.finrank F U :=
    Module.card_eq_pow_finrank (K := F) (V := U)
  have h1_le_q : 1 ≤ Fintype.card F := by omega
  have h1_le_pow : 1 ≤ Fintype.card F ^ Module.finrank F U :=
    Nat.one_le_pow _ _ h1_le_q
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hqbinom_rel
  rw [Nat.cast_mul, Nat.cast_sub h1_le_q, Nat.cast_sub h1_le_pow, ← hcard_U, Nat.cast_one]
    at hcast
  rw [hcard_lines, eq_div_iff hq_sub_ne]
  calc
    (qBinom (Fintype.card F) (Module.finrank F U) 1 : ℕ) * σ * ((Fintype.card F : ℝ) - 1)
      = ((qBinom (Fintype.card F) (Module.finrank F U) 1 : ℕ) : ℝ) *
          ((Fintype.card F : ℝ) - 1) * σ := by ring
    _ = ((Fintype.card U : ℝ) - 1) * σ := by rw [hcast]

/-- **Theorem 2.4(1) (Equation 2.11, Section 2.3, p. 4 & Section 3, p. 6)**:
Let $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ be a generator matrix of $C$ with
$\dim_{\mathbb{F}}(C) = k$ and column map $\tau$. If Equation (2.10) holds with
$\sigma \in \mathbb{R}$, then for any subspace $D \le_{\mathbb{F}} C$ with
$\dim_{\mathbb{F}}(D) = s$,
$$\mathrm{Wt}(D) = \frac{(q^k - q^{k-s})\sigma}{q - 1}.$$ -/
theorem subspaceWt_eq_of_sum_colMap_mem_line_eq [Fintype F] (ω : Ω → ℝ) {k : ℕ}
    {C : LinearCode F Ω} {G : Matrix (Fin k) Ω F}
    (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    {σ : ℝ}
    (h210 : ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
      ∑ i ∈ (@Finset.filter Ω (fun i ↦ colMap G i ∈ I) (Classical.decPred _) (subspaceChi C)),
        ω i = σ)
    {D : LinearCode F Ω} (hDC : D ≤ C) {s : ℕ} (hD : Module.finrank F D = s) :
    subspaceWt ω D =
      (((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ (k - s)) * σ) /
        ((Fintype.card F : ℝ) - 1) := by
  classical
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rwa [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def] at hG
  have hinj : Function.Injective G.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
    rw [hrange, hC, Module.finrank_fin_fun] at hrn
    omega
  let B : Submodule F (Fin k → F) := D.comap G.vecMulLinear
  have hB_map : B.map G.vecMulLinear = D := by
    rw [Submodule.map_comap_eq, hrange, inf_eq_right.mpr hDC]
  have hB_dim : Module.finrank F B = s := by
    rw [← hD, ← hB_map]
    exact (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq
  have hB_dual_dim : Module.finrank F B.euclideanDual = k - s := by
    have h := Submodule.finrank_add_finrank_euclideanDual B
    rw [Fintype.card_fin, hB_dim] at h
    omega
  have h33 := subspaceWt_generatedBy_subspace_eq ω hC hG B
  rw [hB_map, orthogonalSubspace_coe_eq_euclideanDual] at h33
  have hWt_C :
      subspaceWt ω C =
        (((Fintype.card F : ℝ) ^ k - 1) * σ) / ((Fintype.card F : ℝ) - 1) := by
    have htop := sum_omega_colMap_mem_subspace_eq ω hC hG h210 (⊤ : Submodule F (Fin k → F))
    have hfilter_top :
        (subspaceChi C).filter (fun i ↦ colMap G i ∈ (⊤ : Submodule F (Fin k → F))) =
          subspaceChi C := by
      ext i
      simp
    have hcard_top :
        Fintype.card (⊤ : Submodule F (Fin k → F)) = Fintype.card F ^ k := by
      rw [Module.card_eq_pow_finrank (K := F), finrank_top, Module.finrank_fin_fun]
    rw [hfilter_top, hcard_top, Nat.cast_pow] at htop
    exact htop
  have hWt_dual :
      (∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ B.euclideanDual), ω i) =
        (((Fintype.card F : ℝ) ^ (k - s) - 1) * σ) / ((Fintype.card F : ℝ) - 1) := by
    have hU := sum_omega_colMap_mem_subspace_eq ω hC hG h210 B.euclideanDual
    have hcard_U :
        Fintype.card B.euclideanDual = Fintype.card F ^ (k - s) := by
      rw [Module.card_eq_pow_finrank (K := F), hB_dual_dim]
    rw [hcard_U, Nat.cast_pow] at hU
    exact hU
  rw [h33, hWt_C, hWt_dual]
  ring

/-- **Theorem 2.4(1) (Equation 2.10, Section 2.3, p. 4 & Section 3, p. 6)**:
Let $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ be a generator matrix of $C$ with
$\dim_{\mathbb{F}}(C) = k \ge 1$ and column map $\tau$. Then $C$ is a constant weight code if and
only if there exists $\sigma \in \mathbb{R}$ such that for every $I \le_{\mathbb{F}}
\mathbb{F}^{[k]}$ with $\dim_{\mathbb{F}}(I) = 1$,
$$\sum_{i \in \chi(C),\ \tau(i) \in I} \omega(i) = \sigma.$$ -/
theorem isConstantWeightCode_iff_exists_sum_colMap_mem_line_eq [Finite F] (ω : Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {C : LinearCode F Ω} {G : Matrix (Fin k) Ω F}
    (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    [∀ I : Submodule F (Fin k → F), DecidablePred (fun i : Ω ↦ colMap G i ∈ I)] :
    IsConstantWeightCode ω C ↔
      ∃ σ : ℝ, ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
        (∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I), ω i) = σ := by
  classical
  cases nonempty_fintype F
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rwa [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def] at hG
  have hinj : Function.Injective G.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
    rw [hrange, hC, Module.finrank_fin_fun] at hrn
    omega
  constructor
  · intro hconst
    have hex_line : ∃ I₀ : Submodule F (Fin k → F), Module.finrank F I₀ = 1 := by
      obtain ⟨I₀, -, hI₀⟩ :=
        Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin k → F)) (h := 1)
          (by rw [finrank_top, Module.finrank_fin_fun]; exact hk)
      exact ⟨I₀, hI₀⟩
    rcases hex_line with ⟨I₀, hI₀⟩
    refine ⟨∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I₀), ω i, fun I hI ↦ ?_⟩
    rw [Finset.filter_congr_decidable (p := fun i ↦ colMap G i ∈ I),
      Finset.filter_congr_decidable (p := fun i ↦ colMap G i ∈ I₀)]
    let B : Submodule F (Fin k → F) := I.euclideanDual
    let B₀ : Submodule F (Fin k → F) := I₀.euclideanDual
    let D : LinearCode F Ω := B.map G.vecMulLinear
    let D₀ : LinearCode F Ω := B₀.map G.vecMulLinear
    have hDC : D ≤ C := by
      rw [← hrange]
      rintro _ ⟨γ, _, rfl⟩
      exact ⟨γ, rfl⟩
    have hD₀C : D₀ ≤ C := by
      rw [← hrange]
      rintro _ ⟨γ, _, rfl⟩
      exact ⟨γ, rfl⟩
    have hB_dim : Module.finrank F B = k - 1 := by
      have h := Submodule.finrank_add_finrank_euclideanDual I
      change Module.finrank F I + Module.finrank F B = Fintype.card (Fin k) at h
      rw [Fintype.card_fin, hI] at h
      omega
    have hB₀_dim : Module.finrank F B₀ = k - 1 := by
      have h := Submodule.finrank_add_finrank_euclideanDual I₀
      change Module.finrank F I₀ + Module.finrank F B₀ = Fintype.card (Fin k) at h
      rw [Fintype.card_fin, hI₀] at h
      omega
    have hD_dim : Module.finrank F D = k - 1 := by
      rw [← hB_dim]
      exact (Submodule.equivMapOfInjective G.vecMulLinear hinj B).symm.finrank_eq
    have hD₀_dim : Module.finrank F D₀ = k - 1 := by
      rw [← hB₀_dim]
      exact (Submodule.equivMapOfInjective G.vecMulLinear hinj B₀).symm.finrank_eq
    have hWt_eq : subspaceWt ω D = subspaceWt ω D₀ :=
      hconst.subspaceWt_eq_of_finrank_eq hDC hD₀C (by rw [hD_dim, hD₀_dim])
    have h33_I := subspaceWt_generatedBy_subspace_eq ω hC hG B
    have h33_I₀ := subspaceWt_generatedBy_subspace_eq ω hC hG B₀
    rw [orthogonalSubspace_coe_eq_euclideanDual, Submodule.euclideanDual_euclideanDual]
      at h33_I h33_I₀
    change subspaceWt ω D = _ at h33_I
    change subspaceWt ω D₀ = _ at h33_I₀
    linarith
  · rintro ⟨σ, hσ⟩
    have h210 :
        ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
          ∑ i ∈ (@Finset.filter Ω (fun i ↦ colMap G i ∈ I) (Classical.decPred _) (subspaceChi C)),
            ω i = σ := by
      intro I hI
      rw [← hσ I hI]
      congr
    intro α hα hα0 β hβ hβ0
    have hαC : (F ∙ α) ≤ C := (Submodule.span_singleton_le_iff_mem _ _).mpr hα
    have hβC : (F ∙ β) ≤ C := (Submodule.span_singleton_le_iff_mem _ _).mpr hβ
    have hα_wt :=
      subspaceWt_eq_of_sum_colMap_mem_line_eq ω hC hG h210 hαC (finrank_span_singleton hα0)
    have hβ_wt :=
      subspaceWt_eq_of_sum_colMap_mem_line_eq ω hC hG h210 hβC (finrank_span_singleton hβ0)
    rw [subspaceWt_span_singleton] at hα_wt hβ_wt
    rw [hα_wt, hβ_wt]

/-- **Theorem 2.4(2) (Sufficiency of Equation 2.12, Section 2.3, p. 4 & Section 3, p. 6)**:
Let $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ be a generator matrix of $C$ with
$\dim_{\mathbb{F}}(C) = k \ge 1$ and column map $\tau$. If for any $1$-dimensional subspaces
$I, J \le_{\mathbb{F}} \mathbb{F}^{[k]}$ and any $b \in \mathbb{R}$,
$$|\{i \in \chi(C) \mid \tau(i) \in I,\ \omega(i) = b\}| =
  |\{j \in \chi(C) \mid \tau(j) \in J,\ \omega(j) = b\}|,$$
then $C$ is a constant weight code. -/
theorem isConstantWeightCode_of_card_colMap_mem_line_weight_eq [Finite F] (ω : Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {C : LinearCode F Ω} {G : Matrix (Fin k) Ω F}
    (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    [∀ I : Submodule F (Fin k → F), ∀ b : ℝ,
      DecidablePred (fun i : Ω ↦ colMap G i ∈ I ∧ ω i = b)]
    (h212 : ∀ I J : Submodule F (Fin k → F),
      Module.finrank F I = 1 → Module.finrank F J = 1 → ∀ b : ℝ,
        ((subspaceChi C).filter (fun i ↦ colMap G i ∈ I ∧ ω i = b)).card =
          ((subspaceChi C).filter (fun j ↦ colMap G j ∈ J ∧ ω j = b)).card) :
    IsConstantWeightCode ω C := by
  classical
  rw [isConstantWeightCode_iff_exists_sum_colMap_mem_line_eq ω hk hC hG]
  obtain ⟨I₀, -, hI₀⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin k → F)) (h := 1)
      (by rw [finrank_top, Module.finrank_fin_fun]; exact hk)
  refine ⟨∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I₀), ω i, fun I hI ↦ ?_⟩
  refine sum_eq_of_card_filter_weight_eq ω _ _ fun b ↦ ?_
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable,
    Finset.filter_filter, Finset.filter_filter]
  convert h212 I I₀ hI hI₀ b

/-- **Theorem 2.4(2) (Necessity of Equation 2.12 under UDP, Section 2.3, p. 4 & Section 3, p. 6)**:
Let $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ be a generator matrix of $C$ with
$\dim_{\mathbb{F}}(C) = k \ge 1$ and column map $\tau$. If $(\chi(C), \omega)$ satisfies UDP and
$C$ is a constant weight code, then Equation (2.12) holds for all $1$-dimensional subspaces
$I, J \le_{\mathbb{F}} \mathbb{F}^{[k]}$. -/
theorem card_colMap_mem_line_weight_eq_of_isConstantWeightCode [Finite F] (ω : Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {C : LinearCode F Ω} {G : Matrix (Fin k) Ω F}
    (hC : Module.finrank F C = k) (hG : C.IsGeneratorMatrix G)
    (hudp : SatisfiesSingleUDP ω (subspaceChi C))
    (hconst : IsConstantWeightCode ω C)
    {I J : Submodule F (Fin k → F)}
    (hI : Module.finrank F I = 1) (hJ : Module.finrank F J = 1) (b : ℝ)
    [DecidablePred (fun i : Ω ↦ colMap G i ∈ I ∧ ω i = b)]
    [DecidablePred (fun j : Ω ↦ colMap G j ∈ J ∧ ω j = b)] :
    ((subspaceChi C).filter (fun i ↦ colMap G i ∈ I ∧ ω i = b)).card =
      ((subspaceChi C).filter (fun j ↦ colMap G j ∈ J ∧ ω j = b)).card := by
  classical
  obtain ⟨σ, hσ⟩ :=
    (isConstantWeightCode_iff_exists_sum_colMap_mem_line_eq ω hk hC hG).mp hconst
  have hsum :
      (∑ i ∈ (subspaceChi C).filter (fun i ↦ colMap G i ∈ I), ω i) =
        (∑ j ∈ (subspaceChi C).filter (fun j ↦ colMap G j ∈ J), ω j) := by
    rw [hσ I hI, hσ J hJ]
  have hcard :=
    hudp ((subspaceChi C).filter (fun i ↦ colMap G i ∈ I)) (Finset.filter_subset _ _)
      ((subspaceChi C).filter (fun j ↦ colMap G j ∈ J)) (Finset.filter_subset _ _) hsum b
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable,
    Finset.filter_filter, Finset.filter_filter] at hcard
  convert hcard

end Theorem2_4

/-! ### Remark 2.2: Recovering `[5, Theorem 1]` and Bonisoli's theorem at $\omega \equiv 1$ -/

section Remark2_2

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- **Remark 2.2 (Recovering [5, Theorem 1], forward direction)**: Specializing Proposition 2.2
to $\omega \equiv 1$ via `subspaceWt_const_one_eq_ncard_subcodeSupport`, if $C \le_{\mathbb{F}}
\mathbf{H}$ is an equidistant code, then any two subspaces $D, Q \le_{\mathbb{F}} C$ of equal
dimension satisfy $|\chi(D)| = |\chi(Q)|$ (`(TauCeti.subcodeSupport D).ncard =
(TauCeti.subcodeSupport Q).ncard`). -/
theorem IsEquidistantCode.ncard_subcodeSupport_eq_of_finrank_eq [Finite F] [DecidableEq F]
    {C : LinearCode F Ω} {w : ℕ} (hC : TauCeti.IsEquidistantCode C w)
    {D Q : LinearCode F Ω} (hDC : D ≤ C) (hQC : Q ≤ C)
    (hdim : Module.finrank F Q = Module.finrank F D) :
    (TauCeti.subcodeSupport D).ncard = (TauCeti.subcodeSupport Q).ncard := by
  have hconst : IsConstantWeightCode (fun _ : Ω ↦ (1 : ℝ)) C :=
    (isConstantWeightCode_const_one_iff_exists_isEquidistantCode C).mpr ⟨w, hC⟩
  have hwt := hconst.subspaceWt_eq_of_finrank_eq hDC hQC hdim
  rw [subspaceWt_const_one_eq_ncard_subcodeSupport,
    subspaceWt_const_one_eq_ncard_subcodeSupport] at hwt
  exact Nat.cast_injective hwt

/-- **Remark 2.2 (Recovering [5, Theorem 1], converse direction)**: Specializing Proposition 2.2
to $\omega \equiv 1$, if $\dim_{\mathbb{F}}(C) = k$ and there exists $m \in \{1, \dots, k - 1\}$
such that all $m$-dimensional subspaces $D \le_{\mathbb{F}} C$ have the same effective length
`(TauCeti.subcodeSupport D).ncard`, then $C$ is an equidistant (constant-weight) Hamming code. -/
theorem exists_isEquidistantCode_of_ncard_subcodeSupport_eq [Finite F] [DecidableEq F]
    {C : LinearCode F Ω} {k m : ℕ} (hk : Module.finrank F C = k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (hsub : ∀ D Q : LinearCode F Ω, D ≤ C → Q ≤ C →
      Module.finrank F D = m → Module.finrank F Q = m →
        (TauCeti.subcodeSupport D).ncard = (TauCeti.subcodeSupport Q).ncard) :
    ∃ w : ℕ, TauCeti.IsEquidistantCode C w := by
  rw [← isConstantWeightCode_const_one_iff_exists_isEquidistantCode]
  refine isConstantWeightCode_of_subspaceWt_eq_of_finrank_eq hk hm1 hmk
    fun D Q hDC hQC hDm hQm ↦ ?_
  rw [subspaceWt_const_one_eq_ncard_subcodeSupport,
    subspaceWt_const_one_eq_ncard_subcodeSupport]
  exact congrArg Nat.cast (hsub D Q hDC hQC hDm hQm)

/-- **Remark 2.2 (Uniform column-line multiplicity via Theorem 2.4(2) and Equation 2.11)**:
Applying Theorem 2.4(2) (`card_colMap_mem_line_weight_eq_of_isConstantWeightCode`) and
Equation (2.11) (`subspaceWt_eq_of_sum_colMap_mem_line_eq`) at $\omega \equiv 1$ (where UDP
holds automatically via `satisfiesSingleUDP_const_one`), every equidistant code $C$ of dimension
$k \ge 1$ and constant weight $w$ with generator matrix $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$
has $w = m q^{k-1}$ for some integer $m \ge 1$ such that every $1$-dimensional subspace
$I \le_{\mathbb{F}} \mathbb{F}^{[k]}$ contains exactly $m$ nonzero columns of $G$. -/
theorem card_colMap_mem_line_eq_const_of_isEquidistantCode [Fintype F] [DecidableEq F]
    {C : LinearCode F Ω} {w k : ℕ} (hC : TauCeti.IsEquidistantCode C w)
    (hk : Module.finrank F C = k) (hk1 : 1 ≤ k) {G : Matrix (Fin k) Ω F}
    (hG : C.IsGeneratorMatrix G) :
    ∃ m ≥ 1, w = m * Fintype.card F ^ (k - 1) ∧
      ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
        (@Finset.filter Ω (fun i : Ω ↦ colMap G i ≠ 0 ∧ colMap G i ∈ I)
          (Classical.decPred _) Finset.univ).card = m := by
  classical
  have hconst : IsConstantWeightCode (fun _ : Ω ↦ (1 : ℝ)) C :=
    (isConstantWeightCode_const_one_iff_exists_isEquidistantCode C).mpr ⟨w, hC⟩
  have hudp : SatisfiesSingleUDP (fun _ : Ω ↦ (1 : ℝ)) (subspaceChi C) :=
    satisfiesSingleUDP_const_one.mono (Finset.subset_univ _) (Finset.subset_univ _)
  obtain ⟨I₀, -, hI₀⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin k → F)) (h := 1)
      (by rw [finrank_top, Module.finrank_fin_fun]; exact hk1)
  let m : ℕ :=
    (Finset.univ.filter (fun i : Ω ↦ colMap G i ≠ 0 ∧ colMap G i ∈ I₀)).card
  have hfilter_eq (I : Submodule F (Fin k → F)) :
      (subspaceChi C).filter (fun i ↦ colMap G i ∈ I) =
        Finset.univ.filter (fun i : Ω ↦ colMap G i ≠ 0 ∧ colMap G i ∈ I) := by
    ext i
    simp [mem_subspaceChi_iff_colMap_ne_zero hk hG]
  have hcard_eq (I : Submodule F (Fin k → F)) (hI : Module.finrank F I = 1) :
      (Finset.univ.filter (fun i : Ω ↦ colMap G i ≠ 0 ∧ colMap G i ∈ I)).card = m := by
    have h212 :=
      card_colMap_mem_line_weight_eq_of_isConstantWeightCode
        (fun _ : Ω ↦ (1 : ℝ)) hk1 hk hG hudp hconst hI hI₀ 1
    rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable] at h212
    have hsub (J : Submodule F (Fin k → F)) :
        (subspaceChi C).filter (fun i ↦ colMap G i ∈ J ∧ (1 : ℝ) = 1) =
          (subspaceChi C).filter (fun i ↦ colMap G i ∈ J) := by
      ext i
      simp
    rw [hsub I, hsub I₀, hfilter_eq I, hfilter_eq I₀] at h212
    exact h212
  have h210 : ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
      ∑ i ∈ (@Finset.filter Ω (fun i ↦ colMap G i ∈ I) (Classical.decPred _) (subspaceChi C)),
        (1 : ℝ) = (m : ℝ) := by
    intro I hI
    rw [Finset.filter_congr_decidable, hfilter_eq I, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcard_eq I hI]
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := C)).mp (by omega)
  have hv0 : (v : Ω → F) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
  have hDC : (F ∙ (v : Ω → F)) ≤ C := (Submodule.span_singleton_le_iff_mem _ _).mpr v.2
  have h211 := subspaceWt_eq_of_sum_colMap_mem_line_eq (fun _ : Ω ↦ (1 : ℝ)) hk hG h210
    hDC (finrank_span_singleton hv0)
  have hnorm_v : hammingNorm (v : Ω → F) = w :=
    (TauCeti.isEquidistantCode_iff.mp hC) (v : Ω → F) v.2 hv0
  rw [subspaceWt_span_singleton, wt_const_one, hnorm_v] at h211
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hpow_sub : (q : ℝ) ^ k - (q : ℝ) ^ (k - 1) = (q : ℝ) ^ (k - 1) * ((q : ℝ) - 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hpow_k : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
      conv_lhs => rw [hk_eq]
      rw [pow_succ]
    rw [hpow_k]
    ring
  rw [hpow_sub, mul_right_comm, mul_div_cancel_right₀ _ hq1_ne, mul_comm] at h211
  have hw_eq : w = m * q ^ (k - 1) := by
    exact_mod_cast h211
  have hw_pos : 0 < w := by
    rw [← hnorm_v, ← card_supp_eq_hammingNorm, Finset.card_pos,
      Finset.nonempty_iff_ne_empty, Ne, supp_eq_empty_iff]
    exact hv0
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, zero_mul] at hw_eq
    omega
  refine ⟨m, hm1, hw_eq, fun I hI ↦ ?_⟩
  rw [Finset.filter_congr_decidable]
  exact hcard_eq I hI

/-- **Remark 2.2 (Recovering Bonisoli's theorem from Theorem 2.4)**: Using Theorem 2.4(2) and
Equation (2.11) via `card_colMap_mem_line_eq_const_of_isEquidistantCode`, every equidistant
Hamming metric code $C \le_{\mathbb{F}} \mathbf{H}$ of dimension $k \ge 1$ is monomially
equivalent to `TauCeti.replicatedSimplexCode F (Fin k → F) m z` (an $m$-fold repetition of the
dual of the projective Hamming code padded with $z$ zero coordinates) with constant weight
$w = m q^{k-1}$. -/
theorem exists_isMonomialEquivalent_replicatedSimplexCode_of_isEquidistantCode [Fintype F]
    [DecidableEq F] {C : LinearCode F Ω} {w : ℕ}
    (hC : TauCeti.IsEquidistantCode C w) (hr : 1 ≤ Module.finrank F C) :
    ∃ m ≥ 1, ∃ z : ℕ,
      w = m * Fintype.card F ^ (Module.finrank F C - 1) ∧
      TauCeti.IsMonomialEquivalent C
        (TauCeti.replicatedSimplexCode F (Fin (Module.finrank F C) → F) m z) := by
  classical
  set k := Module.finrank F C
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  obtain ⟨m, hm1, hw_eq, hcount⟩ :=
    card_colMap_mem_line_eq_const_of_isEquidistantCode hC rfl hr hG
  let enc : (Fin k → F) ≃ₗ[F] C := hG.encodingEquiv hli
  have henc_apply (x : Fin k → F) (i : Ω) : (enc x : Ω → F) i = x ⬝ᵥ colMap G i := by
    change ((hG.encodingEquiv hli x : Ω → F) i) = x ⬝ᵥ colMap G i
    rw [hG.coe_encodingEquiv_apply, vecMul_apply_eq_dotProduct_colMap]
  have : Finite (Projectivization F (Fin k → F)) :=
    (Projectivization.finite_iff_of_finite F (Fin k → F)).mpr (Finite.of_fintype _)
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  let fiber : Projectivization F (Fin k → F) → Finset Ω :=
    fun p ↦ Finset.univ.filter fun i ↦
      ∃ h : colMap G i ≠ 0, Projectivization.mk F (colMap G i) h = p
  have hfiber_eq (p : Projectivization F (Fin k → F)) :
      fiber p = Finset.univ.filter (fun i : Ω ↦ colMap G i ≠ 0 ∧ colMap G i ∈ (F ∙ p.rep)) := by
    ext i
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hi, rfl⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (colMap G i) hi
      refine ⟨hi, (a⁻¹ : Fˣ), ?_⟩
      simpa [Units.smul_def, smul_smul] using (congrArg ((a⁻¹ : Fˣ) • ·) ha).symm
    · rintro ⟨hi, c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hi hc.symm
      refine ⟨hi, ?_⟩
      rw [← p.mk_rep, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 c hc0, hc⟩
  have hfiber_card (p : Projectivization F (Fin k → F)) : (fiber p).card = m := by
    rw [hfiber_eq p]
    have hc := hcount (F ∙ p.rep) (finrank_span_singleton p.rep_ne_zero)
    rwa [Finset.filter_congr_decidable] at hc
  let S_z : Finset Ω := Finset.univ.filter fun i ↦ colMap G i = 0
  let ep : ∀ p : Projectivization F (Fin k → F), fiber p ≃ Fin m :=
    fun p ↦ Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfiber_card p])
  let ez : S_z ≃ Fin S_z.card := Fintype.equivFinOfCardEq (Fintype.card_coe S_z)
  let σ : Ω ≃ Projectivization F (Fin k → F) × Fin m ⊕ Fin S_z.card :=
    { toFun := fun i ↦
        if hi : colMap G i = 0 then Sum.inr (ez ⟨i, by simp [S_z, hi]⟩)
        else Sum.inl (Projectivization.mk F (colMap G i) hi,
          ep (Projectivization.mk F (colMap G i) hi) ⟨i, by simp [fiber, hi]⟩)
      invFun := Sum.elim (fun pj ↦ ((ep pj.1).symm pj.2 : Ω)) (fun j ↦ (ez.symm j : Ω))
      left_inv := fun i ↦ by by_cases hi : colMap G i = 0 <;> simp [hi]
      right_inv := fun y ↦ by
        rcases y with ⟨p, j⟩ | r
        · set i : Ω := ((ep p).symm j : Ω)
          have hi_mem : i ∈ fiber p := ((ep p).symm j).2
          rcases (Finset.mem_filter.mp hi_mem).2 with ⟨hvi, hp⟩
          change (if hi : colMap G i = 0 then _ else _) = Sum.inl (p, j)
          simp only [hvi, ↓reduceDIte]
          have hpair : ∀ (q : Projectivization F (Fin k → F)) (hq : q = p) (hm : i ∈ fiber q),
              Sum.inl (q, ep q ⟨i, hm⟩) =
                (Sum.inl (p, j) : Projectivization F (Fin k → F) × Fin m ⊕ Fin S_z.card) := by
            rintro _ rfl hm
            simp [i]
          exact hpair _ hp _
        · set i : Ω := (ez.symm r : Ω)
          have hi_zero : colMap G i = 0 := (Finset.mem_filter.mp (ez.symm r).2).2
          simp [i, hi_zero] }
  have hu_ex : ∀ i : Ω, ∃ a : Fˣ,
      (hi : colMap G i ≠ 0) → (a : F) • colMap G i = (Projectivization.mk F (colMap G i) hi).rep :=
    fun i ↦ by
      by_cases hi : colMap G i = 0
      · exact ⟨1, fun h ↦ (h hi).elim⟩
      · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (colMap G i) hi
        exact ⟨a, fun _ ↦ by simpa [Units.smul_def] using ha⟩
  choose u hu using hu_ex
  let dualEquiv : (Fin k → F) ≃ₗ[F] Module.Dual F (Fin k → F) :=
    { toFun := fun x ↦
        { toFun := fun v ↦ x ⬝ᵥ v
          map_add' := fun v₁ v₂ ↦ dotProduct_add x v₁ v₂
          map_smul' := fun c v ↦ by simp [dotProduct_smul] }
      invFun := fun φ j ↦ φ (Pi.single j 1)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun v ↦ add_dotProduct x₁ x₂ v
      map_smul' := fun c x ↦ LinearMap.ext fun v ↦ by simp [smul_dotProduct]
      left_inv := fun x ↦ by ext j; simp [dotProduct_single]
      right_inv := fun φ ↦ LinearMap.ext fun v ↦ by
        have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : F) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp [dotProduct, map_sum, mul_comm] }
  have hmap_enc (x : Fin k → F) :
      TauCeti.monomialEquiv u σ (enc x : Ω → F) =
        TauCeti.replicatedSimplexEvalLinearMap F (Fin k → F) m S_z.card (dualEquiv x) := by
    ext z
    rcases z with ⟨p, j⟩ | r
    · set i : Ω := ((ep p).symm j : Ω)
      have hi_mem : i ∈ fiber p := ((ep p).symm j).2
      rcases (Finset.mem_filter.mp hi_mem).2 with ⟨hvi, hp⟩
      have hsymm : σ.symm (Sum.inl (p, j)) = i := rfl
      rw [TauCeti.monomialEquiv_apply, hsymm, henc_apply,
        TauCeti.replicatedSimplexEvalLinearMap_apply_inl]
      have hscale : (u i : F) • colMap G i = p.rep := by
        rw [← hp]
        exact hu i hvi
      calc
        (u i : F) * (x ⬝ᵥ colMap G i) = x ⬝ᵥ ((u i : F) • colMap G i) := by
          rw [dotProduct_smul, smul_eq_mul]
        _ = x ⬝ᵥ p.rep := by rw [hscale]
    · set i : Ω := (ez.symm r : Ω)
      have hi_zero : colMap G i = 0 := (Finset.mem_filter.mp (ez.symm r).2).2
      have hsymm : σ.symm (Sum.inr r) = i := rfl
      rw [TauCeti.monomialEquiv_apply, hsymm, henc_apply, hi_zero, dotProduct_zero, mul_zero,
        TauCeti.replicatedSimplexEvalLinearMap_apply_inr]
  refine ⟨m, hm1, S_z.card, hw_eq, ?_⟩
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨u, σ, ?_⟩
  ext y
  rw [Submodule.mem_map_equiv, TauCeti.mem_replicatedSimplexCode]
  constructor
  · intro hy
    let x : Fin k → F := enc.symm ⟨(TauCeti.monomialEquiv u σ).symm y, hy⟩
    refine ⟨dualEquiv x, ?_⟩
    rw [← hmap_enc x]
    have hx_coe : (enc x : Ω → F) = (TauCeti.monomialEquiv u σ).symm y := by simp [x]
    rw [hx_coe, LinearEquiv.apply_symm_apply]
  · rintro ⟨φ, rfl⟩
    let x : Fin k → F := dualEquiv.symm φ
    have hφ : dualEquiv x = φ := dualEquiv.apply_symm_apply φ
    rw [← hφ, ← hmap_enc x, LinearEquiv.symm_apply_apply]
    exact (enc x).2

/-- **Remark 2.2 (Converse of Bonisoli's characterization)**: Any linear code monomially equivalent
to `TauCeti.replicatedSimplexCode F V m z` (`[Nontrivial V]`) is an equidistant (constant-weight)
code with respect to Hamming weight `ω ≡ 1` of weight `m * |F| ^ (finrank F V - 1)`. -/
theorem isEquidistantCode_of_isMonomialEquivalent_replicatedSimplexCode
    [Fintype F] [DecidableEq F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V]
    {C : LinearCode F Ω} {m z : ℕ}
    (h : TauCeti.IsMonomialEquivalent C (TauCeti.replicatedSimplexCode F V m z)) :
    TauCeti.IsEquidistantCode C (m * Fintype.card F ^ (Module.finrank F V - 1)) ∧
      IsConstantWeightCode (fun _ : Ω ↦ (1 : ℝ)) C := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization F V) :=
    (Projectivization.finite_iff_of_finite F V).mpr inferInstance
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  have heq :
      TauCeti.IsEquidistantCode C (m * Fintype.card F ^ (Module.finrank F V - 1)) :=
    (TauCeti.isEquidistantCode_replicatedSimplexCode F V m z).of_isMonomialEquivalent h.symm
  exact ⟨heq, (isConstantWeightCode_const_one_iff_exists_isEquidistantCode C).mpr ⟨_, heq⟩⟩

end Remark2_2

/-- **Remark 2.2 (Identification of `replicatedSimplexCode` as repeated dual of Hamming code)**:
A word belongs to `TauCeti.replicatedSimplexCode F V m z` if and only if it replicates some
codeword of `(TauCeti.projectiveHammingCode F V).euclideanDual` `m` times across `Fin m` and
vanishes on the `z` padding coordinates. In particular, at `(m, z) = (1, 0)` it is monomially
equivalent to `(TauCeti.projectiveHammingCode F V).euclideanDual`. -/
theorem mem_replicatedSimplexCode_iff_exists_mem_euclideanDual_projectiveHammingCode
    (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Fintype (Projectivization F V)]
    {m z : ℕ} {w : Projectivization F V × Fin m ⊕ Fin z → F} :
    w ∈ TauCeti.replicatedSimplexCode F V m z ↔
      ∃ c ∈ Submodule.euclideanDual (TauCeti.projectiveHammingCode F V),
        (∀ (p : Projectivization F V) (j : Fin m), w (Sum.inl (p, j)) = c p) ∧
          (∀ r : Fin z, w (Sum.inr r) = 0) := by
  rw [TauCeti.mem_replicatedSimplexCode, TauCeti.euclideanDual_projectiveHammingCode]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨TauCeti.projectiveEvalLinearMap F V φ,
      (TauCeti.mem_simplexCode F V).mpr ⟨φ, rfl⟩, ?_, ?_⟩
    · intro p j
      rw [TauCeti.replicatedSimplexEvalLinearMap_apply_inl, TauCeti.projectiveEvalLinearMap_apply]
    · intro r
      rw [TauCeti.replicatedSimplexEvalLinearMap_apply_inr]
  · rintro ⟨c, hc, hinl, hinr⟩
    obtain ⟨φ, rfl⟩ := (TauCeti.mem_simplexCode F V).mp hc
    refine ⟨φ, ?_⟩
    ext (⟨p, j⟩ | r)
    · rw [TauCeti.replicatedSimplexEvalLinearMap_apply_inl,
        ← TauCeti.projectiveEvalLinearMap_apply, ← hinl p j]
    · rw [TauCeti.replicatedSimplexEvalLinearMap_apply_inr, ← hinr r]

/-- At `(m, z) = (1, 0)`, `TauCeti.replicatedSimplexCode F V 1 0` is monomially equivalent to the
Euclidean dual of `TauCeti.projectiveHammingCode F V`. -/
theorem isMonomialEquivalent_replicatedSimplexCode_one_zero_dual_projectiveHammingCode
    (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Fintype (Projectivization F V)] :
    TauCeti.IsMonomialEquivalent (TauCeti.replicatedSimplexCode F V 1 0)
      (Submodule.euclideanDual (TauCeti.projectiveHammingCode F V)) := by
  rw [TauCeti.euclideanDual_projectiveHammingCode]
  exact TauCeti.isMonomialEquivalent_replicatedSimplexCode_one_zero F V

end Papers.arxiv_2511_00809
