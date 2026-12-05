module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.EquivariantDegreeO2
public import Papers.arxiv_2510_10901.IsotypicDecompositionO2

/-!
# Appendix A: $O(2)$-Equivariant Brouwer Degree, Recurrence Formula, and `eq:degree_T`

This module exports the complete formalization of Appendix A (`main.tex:319-420`):
- **Existence and uniqueness (`thm:GpropDeg`)**: the genuine $O(2)$-equivariant degree `degO2`
  satisfies `(G1)` Additivity, `(G2)` Homotopy, `(G3)` Normalization, `(G4)` Existence, `(G5)`
  Multiplicativity (`degO2_multiplicativity_prod`, `degO2_multiplicativity_withLp_prod`,
  `degO2_multiplicativity_withLp_ball`), and `(G6)` the Burnside recurrence formula `eq:RF-0`
  (`satisfiesBurnsideRecurrenceO2_degO2`), and any map satisfying `(G6)` coincides with `degO2`
  (`equivariantDegreeO2_unique_of_recurrence`);
- **Derivations from `eq:RF-0`**: equivalence with closed mark equations, `(G3)`, `(G4)`, and
  `(G5)` from closed marks;
- **Subsection A.1**: `eq:RF-1` (`basicDegreeO2_pnat_eq_of_mark_fixed_dim`,
  `neg_basisO2_eq_of_mark_trivial_dim`), basic degree evaluations (`degO2_neg_ball_foldedRepSpace`,
  `degO2_neg_ball_trivialRepSpace`, `degO2_neg_ball_detRepSpace`), the genuine linear
  equivariant degree product formula `eq:degree_T` (`degO2_equivariantCLE_ball_eq`), and its
  involutivity (`degO2_equivariantCLE_ball_mul_self`).
-/

public section

namespace Papers.arxiv_2510_10901

/-- **Theorem `thm:GpropDeg` (Existence under `(G1)`–`(G6)` / `eq:RF-0`, `main.tex:333-381`)**:
there exists an $O(2)$-equivariant degree assignment `deg : EquivariantDegreeMapO2` satisfying
`(G1)` Additivity, `(G2)` Homotopy, `(G3)` Normalization, `(G4)` Existence, `(G5)`
Multiplicativity on Cartesian products, and `(G6)` the Burnside recurrence formula `eq:RF-0`
(and any two maps satisfying `eq:RF-0` are equal by `equivariantDegreeO2_unique_of_recurrence`). -/
theorem thm_GpropDeg_existence :
    ∃ deg : EquivariantDegreeMapO2,
      SatisfiesBurnsideRecurrenceO2 deg ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {f : V → V} {Ω Ω₁ Ω₂ : Set V},
          Dynamics.IsAdmissibleGPair O2 f Ω → IsOpen Ω₁ → IsOpen Ω₂ →
          MulAction.IsInvariantSet O2 Ω₁ → MulAction.IsInvariantSet O2 Ω₂ →
          Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω →
          {x ∈ Ω | f x = 0} ⊆ Ω₁ ∪ Ω₂ → deg f Ω = deg f Ω₁ + deg f Ω₂) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {h : ℝ → V → V} {Ω : Set V},
          Dynamics.IsAdmissibleGHomotopy O2 h Ω →
          ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
          deg (h t₁) Ω = deg (h t₂) Ω) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {Ω : Set V},
          Dynamics.IsAdmissibleGPair O2 id Ω → (0 : V) ∈ Ω → deg id Ω = basisO2) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {f : V → V} {Ω : Set V},
          Dynamics.IsAdmissibleGPair O2 f Ω →
          ∀ {H : Subgroup O2}, OrbitType.mk H ∈ closedFiniteWeylOrbitTypes →
          coeffO2 (deg f Ω) (OrbitType.mk H) ≠ 0 →
          ∃ x ∈ Ω, f x = 0 ∧ H ≤ MulAction.stabilizer O2 x) ∧
      (∀ {V₁ V₂ : Type}
          [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
          [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
          [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
          [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
          (_horth₁ : IsOrthogonalO2Rep V₁) (_horth₂ : IsOrthogonalO2Rep V₂)
          {f₁ : V₁ → V₁} {Ω₁ : Set V₁} (_hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ Ω₁)
          {f₂ : V₂ → V₂} {Ω₂ : Set V₂} (_hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ Ω₂),
          deg (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg f₁ Ω₁ * deg f₂ Ω₂) := by
  refine ⟨degO2, satisfiesBurnsideRecurrenceO2_degO2, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ _ _ _ _ _ f Ω Ω₁ Ω₂ hadm hO₁ hO₂ hI₁ hI₂ hdisj h₁ h₂ hcov
    exact degO2_additivity hadm hO₁ hO₂ hI₁ hI₂ hdisj h₁ h₂ hcov
  · intro V _ _ _ _ _ _ _ h Ω hhom t₁ ht₁ t₂ ht₂
    exact degO2_homotopy hhom ht₁ ht₂
  · intro V _ _ _ _ _ _ _ Ω hadm h0
    exact degO2_normalization hadm h0
  · intro V _ _ _ _ _ _ _ f Ω hadm H hH hcoeff
    exact degO2_existence hadm hH hcoeff
  · intro V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ Ω₁ hf₁ f₂ Ω₂ hf₂
    exact degO2_multiplicativity_prod hf₁ hf₂

/-- **Equation `eq:degree_T` (`main.tex:383-414`)**:
for any $O(2)$-equivariant linear isomorphism `T : V ≃L[ℝ] V` on a finite-dimensional
continuous orthogonal $O(2)$-representation $V$,
$$\deg_{O(2)}(T, B(V)) = (-(O(2)))^{\mu_0} \cdot (\deg_{\mathcal{V}_-})^{\mu_-} \cdot
  \prod_{m \in \mathcal{M}(V)} (\deg_{\mathcal{V}_m})^{\mu_m},$$
where $\mu_0, \mu_-, \mu_m$ count strictly negative real eigenvalues (with algebraic
multiplicity) of $T$ on the trivial, determinant, and $m$-folded positive isotypic blocks. -/
theorem thm_eq_degree_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (horth : IsOrthogonalO2Rep V) {T : V ≃L[ℝ] V} (hT : MulAction.IsEquivariant O2 T) :
    degO2 T (Metric.ball 0 1) =
      (-basisO2) ^ negRealRootCount
        (T.toLinearMap.restrict
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly *
      detBasicDegreeO2 ^ negRealRootCount
        (T.toLinearMap.restrict
          (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly *
      ∏ m ∈ activeFoldedFreqs V horth,
        basicDegreeO2 (m : ℕ) ^ negRealRootCount
          (T.toLinearMap.restrict
            (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).charpoly :=
  degO2_equivariantCLE_ball_eq horth hT

/-- **Involutivity of `eq:degree_T` (`main.tex:413-414`)**:
for any $O(2)$-equivariant linear isomorphism `T : V ≃L[ℝ] V` on a finite-dimensional
continuous orthogonal $O(2)$-representation $V$,
$\deg_{O(2)}(T, B(V)) \cdot \deg_{O(2)}(T, B(V)) = (O(2))$. -/
theorem thm_eq_degree_T_mul_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (horth : IsOrthogonalO2Rep V) {T : V ≃L[ℝ] V} (hT : MulAction.IsEquivariant O2 T) :
    degO2 T (Metric.ball 0 1) * degO2 T (Metric.ball 0 1) = basisO2 :=
  degO2_equivariantCLE_ball_mul_self horth hT

end Papers.arxiv_2510_10901
