module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, Wenjuan Chen, "The
   logic of quasi MV star algebras", arXiv:2503.14081, https://arxiv.org/abs/2503.14081v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, and Wenjuan Chen,
"The logic of quasi-MV* algebras", arXiv:2503.14081 (v1), https://arxiv.org/abs/2503.14081v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2503_14081/README.md.
-/

public import PaperLib.Algebra.MVStarAlgebra.Completeness
public import PaperLib.Algebra.MVStarAlgebra.TermEquiv
public import Papers.arxiv_2503_14081.Congruences

/-!
# Linear Algebras and Subdirect Product Representations of Quasi-Wajsberg* Algebras

This module formalizes the linearity theory and subdirect product representation theorems at the
end of Section 4 ("Direct products and congruences of quasi-Wajsberg\* algebras", `main.tex` lines
1255–1284) of Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\* algebras"*
(`arXiv:2503.14081v1`), under standard Lean axioms, building on `MVStarAlgebra`,
`WajsbergStarAlgebra`, `QuasiWajsbergStarAlgebra`, `QuasiWajsbergStarSubalgebra`,
`QuasiWajsbergStarCon`, `cartesianSquareQWS`, and the congruence and quotient infrastructure of
`Papers.arxiv_2503_14081.Congruences`.

## Main declarations

- **Linear MV\*, Wajsberg\*, and quasi-Wajsberg\* algebras**:
  - `IsMVStarLinear`, `isMVStarLinear_def`, `isMVStarLinear_iff`, `isMVStarLinear_symmIcc`;
  - `IsWajsbergStarLinear`, `isWajsbergStarLinear_def`, `isWajsbergStarLinear_iff`,
    `toMVStarAlgebra_isMVStarLinear_iff`, `toWajsbergStarAlgebra_isWajsbergStarLinear_iff`,
    `toWajsbergStarAlgebra_isWajsbergStarLinear_symmIcc`,
    `wajsbergStarEquiv_isWajsbergStarLinear_iff`, `isWajsbergStarLinear_standardWajsbergStar`,
    `not_isWajsbergStarLinear_prod_standardWajsbergStar`;
  - `IsQuasiWajsbergStarLinear`, `isQuasiWajsbergStarLinear_def`, `isQuasiWajsbergStarLinear_iff`,
    `isQuasiWajsbergStarLinear_toQuasiWajsbergStarAlgebra_iff`,
    `quasiWajsbergStarEquiv_map_qwsLe_iff`,
    `quasiWajsbergStarEquiv_isQuasiWajsbergStarLinear_iff`,
    `quasiWajsbergStarSubalgebra_isQuasiWajsbergStarLinear`,
    `isQuasiWajsbergStarLinear_cartesianSquareQWS`,
    `not_isQuasiWajsbergStarLinear_prod_standardWajsbergStar`.
- **Linearity of flat algebras, `W / τ`, and products with flat factors**:
  - `isQuasiWajsbergStarLinear_of_isFlat`, `isQuasiWajsbergStarLinear_tauQuotient`, and
    `isQuasiWajsbergStarLinear_prod_of_isFlat`.
- **Diagonal product-distributivity homomorphism and boundary counterexamples**:
  - `prodPiQuasiWajsbergStarHom`, `prodPiQuasiWajsbergStarHom_def`,
    `prodPiQuasiWajsbergStarHom_apply`, `prodPiQuasiWajsbergStarHom_injective`,
    `prodPiQuasiWajsbergStarEquivOfUnique`, `prodPiQuasiWajsbergStarEquivOfUnique_def`,
    `prodPiQuasiWajsbergStarEquivOfUnique_apply`,
    `prodPiQuasiWajsbergStarEquivOfUnique_symm_apply`,
    `not_injective_prodPiQuasiWajsbergStarHom_of_isEmpty`,
    `not_surjective_prodPiQuasiWajsbergStarHom`, `nontrivial_tauQuotient_cartesianSquareQWS`, and
    `not_surjective_prodPiQuasiWajsbergStarHom_cartesianSquareQWS`.
- **Subdirect product representation theorems**:
  - `exists_subdirect_linear_mvStar_embedding`,
    `exists_subdirect_linear_wajsbergStar_embedding`,
    `exists_nonempty_subdirect_linear_wajsbergStar_embedding`,
    `exists_linear_prod_tauQuotient_embedding`, and
    `exists_subdirect_linear_quasiWajsbergStar_embedding`.

## Source correspondence

Corresponds to the second half of Section 4 (`main.tex` lines 1255–1284) of
`main.tex` (`arXiv:2503.14081v1`):
- Definition 4.9 (`main.tex` lines 1255–1257) and prose (`main.tex` line 1268):
  `IsMVStarLinear`, `IsWajsbergStarLinear`, `IsQuasiWajsbergStarLinear`, term-equivalence and
  isomorphism invariance lemmas, subalgebra inheritance
  `quasiWajsbergStarSubalgebra_isQuasiWajsbergStarLinear`, and positive/negative concrete model
  witnesses (`isMVStarLinear_symmIcc`, `isWajsbergStarLinear_standardWajsbergStar`,
  `not_isWajsbergStarLinear_prod_standardWajsbergStar`,
  `isQuasiWajsbergStarLinear_cartesianSquareQWS`,
  `not_isQuasiWajsbergStarLinear_prod_standardWajsbergStar`).
- Corollary 4.10 (`\label{CL8}`, `main.tex` lines 1259–1265):
  `isQuasiWajsbergStarLinear_of_isFlat`, `isQuasiWajsbergStarLinear_tauQuotient`, and
  `isQuasiWajsbergStarLinear_prod_of_isFlat`.
- Chang's MV\*-algebra representation prose (`main.tex` line 1268) and Lemma 4.11
  (`\label{l1111}`, `main.tex` lines 1270–1272):
  `exists_subdirect_linear_mvStar_embedding`, `exists_subdirect_linear_wajsbergStar_embedding`,
  and `exists_nonempty_subdirect_linear_wajsbergStar_embedding`.
- Proposition 4.12 (`\label{CL9}`, `main.tex` lines 1274–1283):
  `prodPiQuasiWajsbergStarHom`, `prodPiQuasiWajsbergStarHom_injective`,
  `exists_linear_prod_tauQuotient_embedding`, and
  `exists_subdirect_linear_quasiWajsbergStar_embedding`.

## Formalization Notes

- **Proof of Proposition 4.12 (`\label{CL9}`, `main.tex` lines 1280–1281, `arXiv:2503.14081v1`)**:
  Proposition 4.12 holds unconditionally (`exists_subdirect_linear_quasiWajsbergStar_embedding`).
  In its proof, after embedding $\mathbf{W}$ into $\mathbf{M} \times \mathbf{F}$ (with
  $\mathbf{M} = \mathbf{W}/\mu$ and $\mathbf{F} = \mathbf{W}/\tau$) and $\mathbf{M}$ into
  $\prod_{i \in I} \mathbf{M}_i$, the diagonal-in-$\mathbf{F}$ homomorphism
  $(\prod_{i \in I} \mathbf{M}_i) \times \mathbf{F} \to
  \prod_{i \in I} (\mathbf{M}_i \times \mathbf{F})$
  sending $((x_i)_{i \in I}, y) \mapsto (x_i, y)_{i \in I}$ (`prodPiQuasiWajsbergStarHom`) is
  referred to as an isomorphism. While it is an isomorphism when $I$ is a singleton
  (`prodPiQuasiWajsbergStarEquivOfUnique`), whenever $|I| \ge 2$ and $\mathbf{F}$ is nontrivial
  (for example when $\mathbf{W}$ is the non-regular Cartesian-square quasi-Wajsberg\* algebra of
  Example 3.2, `nontrivial_tauQuotient_cartesianSquareQWS`), it is not surjective because every
  tuple in its image has a constant second coordinate
  (`not_surjective_prodPiQuasiWajsbergStarHom`,
  `not_surjective_prodPiQuasiWajsbergStarHom_cartesianSquareQWS`), and when $I = \varnothing$ with
  $\mathbf{F}$ nontrivial it is not injective
  (`not_injective_prodPiQuasiWajsbergStarHom_of_isEmpty`). Ensuring $I$ is nonempty
  (`exists_nonempty_subdirect_linear_wajsbergStar_embedding`) makes
  `prodPiQuasiWajsbergStarHom` an injective homomorphism (`prodPiQuasiWajsbergStarHom_injective`),
  yielding the direct-product embedding `exists_linear_prod_tauQuotient_embedding`; corestricting
  each coordinate to its image subalgebra via
  `quasiWajsbergStarSubalgebra_isQuasiWajsbergStarLinear` then establishes Proposition 4.12 in
  full Birkhoff subdirect-product strength.
-/

public section

namespace Papers.arxiv_2503_14081

open MVStarAlgebra WajsbergStarAlgebra QuasiWajsbergStarAlgebra

/-! ### Linear MV*, Wajsberg*, and Quasi-Wajsberg* Algebras -/

/-- An MV*-algebra `B` is *linear* if its natural partial order `msLe` is total: for all
`x, y ∈ B`, either `x ≤ y` or `y ≤ x`. -/
def IsMVStarLinear (B : Type*) [MVStarAlgebra B] : Prop :=
  ∀ x y : B, msLe x y ∨ msLe y x

/-- Propositional equality unfolding `IsMVStarLinear`. -/
theorem isMVStarLinear_def (B : Type*) [MVStarAlgebra B] :
    IsMVStarLinear B = (∀ x y : B, msLe x y ∨ msLe y x) := by rfl

/-- Totality characterization of `IsMVStarLinear`. -/
@[simp]
theorem isMVStarLinear_iff (B : Type*) [MVStarAlgebra B] :
    IsMVStarLinear B ↔ ∀ x y : B, msLe x y ∨ msLe y x := by rfl

/-- Every symmetric interval `Set.Icc (-u) u` in a linearly ordered abelian group `G` (`0 ≤ u`) is
a linear MV*-algebra. -/
theorem isMVStarLinear_symmIcc {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (u : G) [Fact (0 ≤ u)] : IsMVStarLinear (Set.Icc (-u) u) := by
  rw [isMVStarLinear_iff]
  intro x y
  rw [msLe_symmIcc_iff, msLe_symmIcc_iff]
  exact le_total x y

/-- A Wajsberg*-algebra `M` is *linear* if its induced partial order `wsLe` is total: for all
`x, y ∈ M`, either `x ≤ y` or `y ≤ x`. -/
def IsWajsbergStarLinear (M : Type*) [WajsbergStarAlgebra M] : Prop :=
  ∀ x y : M, wsLe x y ∨ wsLe y x

/-- Propositional equality unfolding `IsWajsbergStarLinear`. -/
theorem isWajsbergStarLinear_def (M : Type*) [WajsbergStarAlgebra M] :
    IsWajsbergStarLinear M = (∀ x y : M, wsLe x y ∨ wsLe y x) := by rfl

/-- Totality characterization of `IsWajsbergStarLinear`. -/
@[simp]
theorem isWajsbergStarLinear_iff (M : Type*) [WajsbergStarAlgebra M] :
    IsWajsbergStarLinear M ↔ ∀ x y : M, wsLe x y ∨ wsLe y x := by rfl

/-- Translating a Wajsberg*-algebra `M` to an MV*-algebra via `toMVStarAlgebra` preserves and
reflects linearity. -/
theorem toMVStarAlgebra_isMVStarLinear_iff (M : Type*) [WajsbergStarAlgebra M] :
    @IsMVStarLinear M (toMVStarAlgebra M) ↔ IsWajsbergStarLinear M := by
  simp only [isMVStarLinear_iff, isWajsbergStarLinear_iff, toMVStarAlgebra_msLe_iff]

/-- Translating an MV*-algebra `B` to a Wajsberg*-algebra via `toWajsbergStarAlgebra` preserves
and reflects linearity. -/
theorem toWajsbergStarAlgebra_isWajsbergStarLinear_iff (B : Type*) [MVStarAlgebra B] :
    @IsWajsbergStarLinear B (toWajsbergStarAlgebra B) ↔ IsMVStarLinear B := by
  simp only [isWajsbergStarLinear_iff, isMVStarLinear_iff, toWajsbergStarAlgebra_wsLe_iff]

/-- Translating any symmetric interval `Set.Icc (-u) u` of a linearly ordered abelian group `G`
via `toWajsbergStarAlgebra` produces a linear Wajsberg*-algebra. -/
theorem toWajsbergStarAlgebra_isWajsbergStarLinear_symmIcc {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] :
    @IsWajsbergStarLinear (Set.Icc (-u) u) (toWajsbergStarAlgebra (Set.Icc (-u) u)) :=
  (toWajsbergStarAlgebra_isWajsbergStarLinear_iff _).mpr (isMVStarLinear_symmIcc u)

/-- Isomorphisms of Wajsberg*-algebras preserve and reflect linearity. -/
theorem wajsbergStarEquiv_isWajsbergStarLinear_iff {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] (e : WajsbergStarEquiv M₁ M₂) :
    IsWajsbergStarLinear M₁ ↔ IsWajsbergStarLinear M₂ := by
  simp only [isWajsbergStarLinear_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h' := h (e.symm x) (e.symm y)
    rwa [← e.map_wsLe_iff, ← e.map_wsLe_iff, e.apply_symm_apply, e.apply_symm_apply] at h'
  · exact (h (e x) (e y)).imp (e.map_wsLe_iff x y).mp (e.map_wsLe_iff y x).mp

/-- The standard real Wajsberg*-algebra `[-1, 1]` is linear. -/
theorem isWajsbergStarLinear_standardWajsbergStar :
    IsWajsbergStarLinear StandardWajsbergStar := by
  rw [isWajsbergStarLinear_iff]
  intro x y
  rw [StandardWajsbergStar.wsLe_iff_le, StandardWajsbergStar.wsLe_iff_le]
  exact le_total (x : ℝ) (y : ℝ)

/-- Binary direct products of `StandardWajsbergStar` are not linear (`(1, 0)` and `(0, 1)` are
incomparable). -/
theorem not_isWajsbergStarLinear_prod_standardWajsbergStar :
    ¬ IsWajsbergStarLinear (StandardWajsbergStar × StandardWajsbergStar) := by
  rw [isWajsbergStarLinear_iff]
  intro h
  rcases h (wsOne, wsZero) (wsZero, wsOne) with hle | hle
  · have h1 : wsSup (wsOne : StandardWajsbergStar) wsZero = wsZero :=
      congrArg Prod.fst ((wsLe_def _ _).mp hle)
    have hv := (StandardWajsbergStar.wsLe_iff_le wsOne wsZero).mp ((wsLe_def _ _).mpr h1)
    rw [StandardWajsbergStar.val_wsOne, StandardWajsbergStar.val_wsZero] at hv
    exact (zero_lt_one' ℝ).not_ge hv
  · have h2 : wsSup (wsOne : StandardWajsbergStar) wsZero = wsZero :=
      congrArg Prod.snd ((wsLe_def _ _).mp hle)
    have hv := (StandardWajsbergStar.wsLe_iff_le wsOne wsZero).mp ((wsLe_def _ _).mpr h2)
    rw [StandardWajsbergStar.val_wsOne, StandardWajsbergStar.val_wsZero] at hv
    exact (zero_lt_one' ℝ).not_ge hv

/-- A quasi-Wajsberg* algebra `W` is *linear* if its natural quasi-order `qwsLe` is total: for all
`x, y ∈ W`, either `x ≤ y` or `y ≤ x`. -/
def IsQuasiWajsbergStarLinear (W : Type*) [QuasiWajsbergStarAlgebra W] : Prop :=
  ∀ x y : W, qwsLe x y ∨ qwsLe y x

/-- Propositional equality unfolding `IsQuasiWajsbergStarLinear`. -/
theorem isQuasiWajsbergStarLinear_def (W : Type*) [QuasiWajsbergStarAlgebra W] :
    IsQuasiWajsbergStarLinear W = (∀ x y : W, qwsLe x y ∨ qwsLe y x) := by rfl

/-- Totality characterization of `IsQuasiWajsbergStarLinear`. -/
@[simp]
theorem isQuasiWajsbergStarLinear_iff (W : Type*) [QuasiWajsbergStarAlgebra W] :
    IsQuasiWajsbergStarLinear W ↔ ∀ x y : W, qwsLe x y ∨ qwsLe y x := by rfl

/-- Viewing a `WajsbergStarAlgebra M` as a `QuasiWajsbergStarAlgebra` via
`toQuasiWajsbergStarAlgebra` preserves and reflects linearity. -/
theorem isQuasiWajsbergStarLinear_toQuasiWajsbergStarAlgebra_iff (M : Type*)
    [WajsbergStarAlgebra M] :
    @IsQuasiWajsbergStarLinear M (toQuasiWajsbergStarAlgebra M) ↔ IsWajsbergStarLinear M := by
  simp only [isQuasiWajsbergStarLinear_iff, isWajsbergStarLinear_iff, qwsLe_iff_wsLe]

/-- Isomorphisms of quasi-Wajsberg* algebras preserve and reflect the natural quasi-order
`qwsLe`. -/
theorem quasiWajsbergStarEquiv_map_qwsLe_iff {W₁ W₂ : Type*} [QuasiWajsbergStarAlgebra W₁]
    [QuasiWajsbergStarAlgebra W₂] (e : QuasiWajsbergStarEquiv W₁ W₂) (x y : W₁) :
    qwsLe (e x) (e y) ↔ qwsLe x y :=
  ⟨fun h ↦ by
      have hm : qwsLe (e.symm (e x)) (e.symm (e y)) :=
        e.symm.toQuasiWajsbergStarHom.map_qwsLe h
      rwa [e.symm_apply_apply, e.symm_apply_apply] at hm,
    fun h ↦ e.toQuasiWajsbergStarHom.map_qwsLe h⟩

/-- Isomorphisms of quasi-Wajsberg* algebras preserve and reflect linearity. -/
theorem quasiWajsbergStarEquiv_isQuasiWajsbergStarLinear_iff {W₁ W₂ : Type*}
    [QuasiWajsbergStarAlgebra W₁] [QuasiWajsbergStarAlgebra W₂]
    (e : QuasiWajsbergStarEquiv W₁ W₂) :
    IsQuasiWajsbergStarLinear W₁ ↔ IsQuasiWajsbergStarLinear W₂ := by
  simp only [isQuasiWajsbergStarLinear_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h' := h (e.symm x) (e.symm y)
    rwa [← quasiWajsbergStarEquiv_map_qwsLe_iff e, ← quasiWajsbergStarEquiv_map_qwsLe_iff e,
      e.apply_symm_apply, e.apply_symm_apply] at h'
  · exact (h (e x) (e y)).imp
      (quasiWajsbergStarEquiv_map_qwsLe_iff e x y).mp
      (quasiWajsbergStarEquiv_map_qwsLe_iff e y x).mp

/-- Every subalgebra `S` of a linear quasi-Wajsberg* algebra `W` is itself linear. -/
theorem quasiWajsbergStarSubalgebra_isQuasiWajsbergStarLinear {W : Type*}
    [QuasiWajsbergStarAlgebra W] (S : QuasiWajsbergStarSubalgebra W)
    (hW : IsQuasiWajsbergStarLinear W) :
    IsQuasiWajsbergStarLinear S := by
  rw [isQuasiWajsbergStarLinear_iff] at hW ⊢
  intro x y
  have hiff (a b : S) : qwsLe a b ↔ qwsLe a.1 b.1 := by
    rw [qwsLe_def, qwsLe_def, ← Subtype.coe_inj]
    change S.subtypeHom (qwsSup a b) = S.subtypeHom (qwsImp qwsZero b) ↔ _
    rw [S.subtypeHom.map_qwsSup, S.subtypeHom.map_qwsImp, S.subtypeHom.map_qwsZero]
    rfl
  rw [hiff, hiff]
  exact hW x.1 y.1

/-- The Cartesian-square quasi-Wajsberg* algebra `cartesianSquareQWS` on `[-1, 1] × [-1, 1]` is
linear (its natural quasi-order compares first coordinates in `[-1, 1]`). -/
theorem isQuasiWajsbergStarLinear_cartesianSquareQWS :
    @IsQuasiWajsbergStarLinear _ cartesianSquareQWS := by
  rw [@isQuasiWajsbergStarLinear_iff _ cartesianSquareQWS]
  intro x y
  rw [cartesianSquareQWS_qwsLe_iff, cartesianSquareQWS_qwsLe_iff]
  exact le_total x.1 y.1

/-- The direct product `StandardWajsbergStar × StandardWajsbergStar` is not a linear
quasi-Wajsberg* algebra. -/
theorem not_isQuasiWajsbergStarLinear_prod_standardWajsbergStar :
    ¬ IsQuasiWajsbergStarLinear (StandardWajsbergStar × StandardWajsbergStar) := by
  rw [← prod_toQuasiWajsbergStarAlgebra_eq,
    isQuasiWajsbergStarLinear_toQuasiWajsbergStarAlgebra_iff]
  exact not_isWajsbergStarLinear_prod_standardWajsbergStar

/-! ### Linearity of Flat Quasi-Wajsberg* Algebras and Quotients `W / τ` -/

private lemma qwsLe_of_isFlat {W : Type*} [QuasiWajsbergStarAlgebra W] (h : IsFlat W)
    (x y : W) : qwsLe x y := by
  rw [qwsLe_def, isFlat_iff_regular_eq_zero.mp h _ (isRegular_qwsSup x y),
    qwsZero_qwsImp_eq_zero_of_isFlat h y]

/-- Every flat quasi-Wajsberg* algebra (`0 = 1`) is linear (`x ≤ y` holds for all `x, y`). -/
theorem isQuasiWajsbergStarLinear_of_isFlat (W : Type*) [QuasiWajsbergStarAlgebra W]
    (h : IsFlat W) : IsQuasiWajsbergStarLinear W :=
  (isQuasiWajsbergStarLinear_iff W).mpr fun x y ↦ Or.inl (qwsLe_of_isFlat h x y)

/-- For every quasi-Wajsberg* algebra `W`, the quotient `W / τ` is a linear quasi-Wajsberg*
algebra. -/
theorem isQuasiWajsbergStarLinear_tauQuotient (W : Type*) [QuasiWajsbergStarAlgebra W] :
    IsQuasiWajsbergStarLinear (tauCon W).Quotient :=
  isQuasiWajsbergStarLinear_of_isFlat _ (tauQuotient_isFlat W)

/-- The direct product `W × F` of a linear quasi-Wajsberg* algebra `W` with a flat
quasi-Wajsberg* algebra `F` is linear. -/
theorem isQuasiWajsbergStarLinear_prod_of_isFlat {W F : Type*} [QuasiWajsbergStarAlgebra W]
    [QuasiWajsbergStarAlgebra F] (hW : IsQuasiWajsbergStarLinear W) (hF : IsFlat F) :
    IsQuasiWajsbergStarLinear (W × F) := by
  rw [isQuasiWajsbergStarLinear_iff] at hW ⊢
  intro p q
  rw [prod_qwsLe_iff, prod_qwsLe_iff]
  exact (hW p.1 q.1).imp
    (fun h ↦ ⟨h, qwsLe_of_isFlat hF p.2 q.2⟩)
    (fun h ↦ ⟨h, qwsLe_of_isFlat hF q.2 p.2⟩)

/-! ### Diagonal Product-Distributivity Homomorphism and Sharpness Counterexamples -/

section ProdPi
variable {ι : Type*} (M : ι → Type*) [∀ i, QuasiWajsbergStarAlgebra (M i)]
  (F : Type*) [QuasiWajsbergStarAlgebra F]

/-- Canonical diagonal-in-`F` product homomorphism `(∏ i, M i) × F → ∏ i, (M i × F)` sending
`(x, y)` to `fun i ↦ (x i, y)`. -/
def prodPiQuasiWajsbergStarHom :
    QuasiWajsbergStarHom ((∀ i, M i) × F) (∀ i, M i × F) where
  toFun p i := (p.1 i, p.2)
  map_qwsOne' := rfl
  map_qwsNeg' _ := rfl
  map_qwsPos' _ := rfl
  map_qwsNegPart' _ := rfl
  map_qwsImp' _ _ := rfl

/-- Underlying function of `prodPiQuasiWajsbergStarHom`. -/
theorem prodPiQuasiWajsbergStarHom_def :
    ⇑(prodPiQuasiWajsbergStarHom M F) = fun p i ↦ (p.1 i, p.2) := by rfl

/-- Coordinate evaluation of `prodPiQuasiWajsbergStarHom`. -/
@[simp]
theorem prodPiQuasiWajsbergStarHom_apply (p : (∀ i, M i) × F) (i : ι) :
    prodPiQuasiWajsbergStarHom M F p i = (p.1 i, p.2) := by rfl

/-- When the index set `ι` is nonempty, `prodPiQuasiWajsbergStarHom M F` is injective. -/
theorem prodPiQuasiWajsbergStarHom_injective [Nonempty ι] :
    Function.Injective (prodPiQuasiWajsbergStarHom M F) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro p q h
  have h1 : p.1 = q.1 := funext fun i ↦ by
    simpa only [prodPiQuasiWajsbergStarHom_apply] using
      congrArg (fun r : M i × F ↦ r.1) (congrFun h i)
  have h2 : p.2 = q.2 := by
    simpa only [prodPiQuasiWajsbergStarHom_apply] using
      congrArg (fun r : M i₀ × F ↦ r.2) (congrFun h i₀)
  exact Prod.ext h1 h2

/-- When the index set `ι` has a unique element, `prodPiQuasiWajsbergStarHom M F` upgrades to a
quasi-Wajsberg* isomorphism `((∀ i, M i) × F) ≃ (∀ i, M i × F)`. -/
def prodPiQuasiWajsbergStarEquivOfUnique [Unique ι] :
    QuasiWajsbergStarEquiv ((∀ i, M i) × F) (∀ i, M i × F) where
  toFun := prodPiQuasiWajsbergStarHom M F
  invFun g := (fun i ↦ (g i).1, (g default).2)
  left_inv _ := rfl
  right_inv g := funext fun i ↦
    Prod.ext rfl (congrArg (fun j ↦ (g j).2) (Unique.eq_default i).symm)
  map_qwsOne' := rfl
  map_qwsNeg' _ := rfl
  map_qwsPos' _ := rfl
  map_qwsNegPart' _ := rfl
  map_qwsImp' _ _ := rfl

/-- Underlying forward function of `prodPiQuasiWajsbergStarEquivOfUnique`. -/
theorem prodPiQuasiWajsbergStarEquivOfUnique_def [Unique ι] :
    ⇑(prodPiQuasiWajsbergStarEquivOfUnique M F) = fun p i ↦ (p.1 i, p.2) := by rfl

/-- Coordinate evaluation of `prodPiQuasiWajsbergStarEquivOfUnique`. -/
@[simp]
theorem prodPiQuasiWajsbergStarEquivOfUnique_apply [Unique ι] (p : (∀ i, M i) × F) (i : ι) :
    prodPiQuasiWajsbergStarEquivOfUnique M F p i = (p.1 i, p.2) := by rfl

/-- Inverse evaluation of `prodPiQuasiWajsbergStarEquivOfUnique`. -/
@[simp]
theorem prodPiQuasiWajsbergStarEquivOfUnique_symm_apply [Unique ι] (g : ∀ i, M i × F) :
    (prodPiQuasiWajsbergStarEquivOfUnique M F).symm g = (fun i ↦ (g i).1, (g default).2) := by rfl

/-- When `ι` is empty and `F` has at least two distinct elements, `prodPiQuasiWajsbergStarHom M F`
is not injective because its codomain `∀ i : ι, M i × F` is a subsingleton. -/
theorem not_injective_prodPiQuasiWajsbergStarHom_of_isEmpty [IsEmpty ι] [Nontrivial F] :
    ¬ Function.Injective (prodPiQuasiWajsbergStarHom M F) := by
  obtain ⟨f₁, f₂, hf⟩ := exists_pair_ne F
  intro hinj
  have heq : prodPiQuasiWajsbergStarHom M F (qwsOne, f₁) =
      prodPiQuasiWajsbergStarHom M F (qwsOne, f₂) :=
    funext fun i ↦ isEmptyElim i
  exact hf (congrArg Prod.snd (hinj heq))

/-- Whenever both `ι` and `F` have at least two distinct elements,
`prodPiQuasiWajsbergStarHom M F` is not surjective because every tuple in its range has a constant
second coordinate. -/
theorem not_surjective_prodPiQuasiWajsbergStarHom [Nontrivial ι] [Nontrivial F] :
    ¬ Function.Surjective (prodPiQuasiWajsbergStarHom M F) := by
  classical
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne ι
  obtain ⟨f₁, f₂, hf⟩ := exists_pair_ne F
  intro hsurj
  obtain ⟨p, hp⟩ := hsurj (fun i ↦ (qwsOne, if i = i₁ then f₁ else f₂))
  have h₁ : p.2 = f₁ := by
    simpa only [prodPiQuasiWajsbergStarHom_apply, ↓reduceIte] using
      congrArg Prod.snd (congrFun hp i₁)
  have h₂ : p.2 = f₂ := by
    simpa only [prodPiQuasiWajsbergStarHom_apply, hi.symm, ↓reduceIte] using
      congrArg Prod.snd (congrFun hp i₂)
  exact hf (h₁.symm.trans h₂)

end ProdPi

/-- The flat quotient `W / τ` of `cartesianSquareQWS` on `[-1, 1] × [-1, 1]` is nontrivial
(`(0, 0) / τ ≠ (0, 1) / τ` because `(0, 1)` is non-regular). -/
theorem nontrivial_tauQuotient_cartesianSquareQWS :
    Nontrivial
      (@QuasiWajsbergStarCon.Quotient _ cartesianSquareQWS (@tauCon _ cartesianSquareQWS)) := by
  let c := @tauCon _ cartesianSquareQWS
  let a : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 := (wsZero, wsZero)
  let b : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 := (wsZero, wsOne)
  refine ⟨@QuasiWajsbergStarCon.toQuot _ cartesianSquareQWS c a,
    @QuasiWajsbergStarCon.toQuot _ cartesianSquareQWS c b, fun h ↦ ?_⟩
  have hrel := (@tauCon_def _ cartesianSquareQWS a b).mp
    (@QuasiWajsbergStarCon.exact _ cartesianSquareQWS c a b h)
  rcases hrel with heq | ⟨_, hreg⟩
  · have hv := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ (p.2 : ℝ)) heq
    dsimp only [a, b] at hv
    rw [StandardWajsbergStar.val_wsZero, StandardWajsbergStar.val_wsOne] at hv
    exact zero_ne_one hv
  · have hv := (isRegular_cartesianSquareQWS_iff (x := b)).mp hreg
    dsimp only [b] at hv
    rw [StandardWajsbergStar.val_wsOne] at hv
    exact one_ne_zero hv

/-- Concrete counterexample on `ι = Bool`, `M _ = StandardWajsbergStar`, and
`F = cartesianSquareQWS / τ` showing that `prodPiQuasiWajsbergStarHom` is not surjective on
multi-factor decompositions of non-regular quasi-Wajsberg* algebras. -/
theorem not_surjective_prodPiQuasiWajsbergStarHom_cartesianSquareQWS :
    ¬ Function.Surjective
      (@prodPiQuasiWajsbergStarHom Bool (fun _ ↦ StandardWajsbergStar) _
        (@QuasiWajsbergStarCon.Quotient _ cartesianSquareQWS (@tauCon _ cartesianSquareQWS))
        (@QuasiWajsbergStarCon.instQuasiWajsbergStarAlgebraQuotient _ cartesianSquareQWS
          (@tauCon _ cartesianSquareQWS))) := by
  let F := @QuasiWajsbergStarCon.Quotient _ cartesianSquareQWS (@tauCon _ cartesianSquareQWS)
  let instF := @QuasiWajsbergStarCon.instQuasiWajsbergStarAlgebraQuotient _ cartesianSquareQWS
    (@tauCon _ cartesianSquareQWS)
  let _ : Nontrivial F := nontrivial_tauQuotient_cartesianSquareQWS
  exact @not_surjective_prodPiQuasiWajsbergStarHom
    Bool (fun _ ↦ StandardWajsbergStar) _ F instF _ _

/-! ### Subdirect Product Representation Theorems -/

/-- Chang's subdirect representation of MV*-algebras into linear MV*-algebras: every MV*-algebra
`B : Type u` embeds as a subdirect product into an indexed product of linear MV*-algebras in
`Type u`. -/
theorem exists_subdirect_linear_mvStar_embedding.{u} (B : Type u) [MVStarAlgebra B] :
    ∃ (ι : Type u) (L : ι → Type u) (_ : ∀ i, MVStarAlgebra (L i)),
      (∀ i, IsMVStarLinear (L i)) ∧
      ∃ φ : MVStarHom B (∀ i : ι, L i),
        Function.Injective φ ∧ ∀ i : ι, Function.Surjective (fun x ↦ φ x i) := by
  obtain ⟨ι, G, iA, iL, iO, u, hf, _, φ, hinj, hsurj⟩ :=
    MVStarAlgebra.exists_subdirect_symmIcc_embedding B
  let _ := iA; let _ := iL; let _ := iO; let _ := hf
  exact ⟨ι, fun i ↦ Set.Icc (-u i) (u i), inferInstance,
    fun i ↦ isMVStarLinear_symmIcc (u i), φ, hinj, hsurj⟩

/-- Subdirect representation theorem for Wajsberg*-algebras: every Wajsberg*-algebra `M : Type u`
embeds as a subdirect product into an indexed product of linear Wajsberg*-algebras `(L i)_{i : ι}`
in `Type u`, with `Function.Injective φ` and every coordinate projection `fun x ↦ φ x i`
surjective. -/
theorem exists_subdirect_linear_wajsbergStar_embedding.{u} (M : Type u) [WajsbergStarAlgebra M] :
    ∃ (ι : Type u) (L : ι → Type u) (_ : ∀ i, WajsbergStarAlgebra (L i)),
      (∀ i, IsWajsbergStarLinear (L i)) ∧
      ∃ φ : WajsbergStarHom M (∀ i : ι, L i),
        Function.Injective φ ∧ ∀ i : ι, Function.Surjective (fun x ↦ φ x i) := by
  let instB : MVStarAlgebra M := toMVStarAlgebra M
  obtain ⟨ι, G, iA, iL, iO, u, hf, _, φ₀, hinj, hsurj⟩ :=
    @MVStarAlgebra.exists_subdirect_symmIcc_embedding M instB
  let _ := iA; let _ := iL; let _ := iO; let _ := hf
  let L : ι → Type u := fun i ↦ Set.Icc (-u i) (u i)
  let instW (i : ι) : WajsbergStarAlgebra (L i) :=
    MVStarAlgebra.toWajsbergStarAlgebra (Set.Icc (-u i) (u i))
  let _ := instW
  let φ : WajsbergStarHom M (∀ i : ι, L i) :=
    { toFun := φ₀
      map_wsImp' x y := funext fun i ↦ by
        have hxy :
            wsImp x y = @MVStarAlgebra.msAdd M instB (@MVStarAlgebra.msNeg M instB x) y := by
          rw [toMVStarAlgebra_msAdd, toMVStarAlgebra_msNeg, wsNeg_wsNeg]
        rw [hxy]
        exact (congrFun (φ₀.map_msAdd (@MVStarAlgebra.msNeg M instB x) y) i).trans
          (congrArg (fun a ↦ MVStarAlgebra.msAdd a (φ₀ y i)) (congrFun (φ₀.map_msNeg x) i))
      map_wsNeg' x := φ₀.map_msNeg x
      map_wsOne' := φ₀.map_msOne }
  exact ⟨ι, L, instW, fun i ↦ toWajsbergStarAlgebra_isWajsbergStarLinear_symmIcc (u i),
    φ, hinj, hsurj⟩

/-- Nonempty-index refinement of `exists_subdirect_linear_wajsbergStar_embedding`: every
Wajsberg*-algebra `M : Type u` embeds as a subdirect product into a nonempty family
`(L i)_{i : ι}` of linear Wajsberg*-algebras in `Type u`. -/
theorem exists_nonempty_subdirect_linear_wajsbergStar_embedding.{u} (M : Type u)
    [WajsbergStarAlgebra M] :
    ∃ (ι : Type u) (_ : Nonempty ι) (L : ι → Type u) (_ : ∀ i, WajsbergStarAlgebra (L i)),
      (∀ i, IsWajsbergStarLinear (L i)) ∧
      ∃ φ : WajsbergStarHom M (∀ i : ι, L i),
        Function.Injective φ ∧ ∀ i : ι, Function.Surjective (fun x ↦ φ x i) := by
  obtain ⟨ι, L, instL, hLin, φ, hinj, hsurj⟩ :=
    exists_subdirect_linear_wajsbergStar_embedding M
  let _ := instL
  by_cases hne : Nonempty ι
  · exact ⟨ι, hne, L, instL, hLin, φ, hinj, hsurj⟩
  · have hsub (x y : M) : x = y :=
      hinj (funext fun i ↦ ((not_nonempty_iff.mp hne).false i).elim)
    have hM_lin : IsWajsbergStarLinear M :=
      (isWajsbergStarLinear_iff M).mpr fun x y ↦ Or.inl (hsub x y ▸ wsLe_refl x)
    refine ⟨PUnit.{u + 1}, ⟨PUnit.unit⟩, fun _ ↦ M, fun _ ↦ inferInstance, fun _ ↦ hM_lin,
      ⟨fun x _ ↦ x, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩,
      fun x y h ↦ congrFun h PUnit.unit, fun _ y ↦ ⟨y, rfl⟩⟩

/-- Direct-product embedding into linear factors of the form `M i × (W / τ)`, where
`(M i)_{i : ι}` is a nonempty family of linear Wajsberg*-algebras into whose product `W / μ`
embeds. -/
theorem exists_linear_prod_tauQuotient_embedding.{u} (W : Type u) [QuasiWajsbergStarAlgebra W] :
    ∃ (ι : Type u) (_ : Nonempty ι) (M : ι → Type u) (_ : ∀ i, WajsbergStarAlgebra (M i)),
      (∀ i, IsWajsbergStarLinear (M i)) ∧
      (∀ i, IsQuasiWajsbergStarLinear (M i × (tauCon W).Quotient)) ∧
      ∃ ψ₀ : QuasiWajsbergStarHom W (∀ i : ι, M i × (tauCon W).Quotient),
        Function.Injective ψ₀ := by
  let instQ : WajsbergStarAlgebra (muCon W).Quotient := muQuotientWajsbergStarAlgebra W
  obtain ⟨ι, hne, M, instM, hLin, φ, hinj, _⟩ :=
    @exists_nonempty_subdirect_linear_wajsbergStar_embedding (muCon W).Quotient instQ
  let _ := hne; let _ := instM
  let φQ : QuasiWajsbergStarHom (muCon W).Quotient (∀ i : ι, M i) :=
    { toFun := φ
      map_qwsOne' := φ.map_wsOne
      map_qwsNeg' := φ.map_wsNeg
      map_qwsPos' q := by
        rw [qwsPos_of_isRegular (isRegularAlgebra_muQuotient W q)]
        change φ (@WajsbergStarAlgebra.wsImp _ instQ
          (@WajsbergStarAlgebra.wsImp _ instQ q (@WajsbergStarAlgebra.wsOne _ instQ))
          (@WajsbergStarAlgebra.wsOne _ instQ)) = _
        rw [φ.map_wsImp, φ.map_wsImp, φ.map_wsOne]
        rfl
      map_qwsNegPart' q := by
        rw [qwsNegPart_of_isRegular (isRegularAlgebra_muQuotient W q)]
        change φ (@WajsbergStarAlgebra.wsImp _ instQ
          (@WajsbergStarAlgebra.wsImp _ instQ q
            (@WajsbergStarAlgebra.wsNeg _ instQ (@WajsbergStarAlgebra.wsOne _ instQ)))
          (@WajsbergStarAlgebra.wsNeg _ instQ (@WajsbergStarAlgebra.wsOne _ instQ))) = _
        rw [φ.map_wsImp, φ.map_wsImp, φ.map_wsNeg, φ.map_wsOne]
        rfl
      map_qwsImp' := φ.map_wsImp }
  let pairHom : QuasiWajsbergStarHom W ((∀ i : ι, M i) × (tauCon W).Quotient) :=
    (φQ.comp (muCon W).mkHom).prod (tauCon W).mkHom
  let ψ₀ : QuasiWajsbergStarHom W (∀ i : ι, M i × (tauCon W).Quotient) :=
    (prodPiQuasiWajsbergStarHom M (tauCon W).Quotient).comp pairHom
  have hLinProd (i : ι) : IsQuasiWajsbergStarLinear (M i × (tauCon W).Quotient) :=
    isQuasiWajsbergStarLinear_prod_of_isFlat
      ((isQuasiWajsbergStarLinear_toQuasiWajsbergStarAlgebra_iff (M i)).mpr (hLin i))
      (tauQuotient_isFlat W)
  refine ⟨ι, hne, M, instM, hLin, hLinProd, ψ₀, fun x y hxy ↦ ?_⟩
  have hpair : pairHom x = pairHom y := prodPiQuasiWajsbergStarHom_injective M _ hxy
  have hμ : (muCon W).toQuot x = (muCon W).toQuot y := hinj (congrArg Prod.fst hpair)
  have hτ : (tauCon W).toQuot x = (tauCon W).toQuot y := congrArg Prod.snd hpair
  exact subdirectEmbedHom_injective W (Prod.ext hμ hτ)

/-- Subdirect representation theorem for quasi-Wajsberg* algebras: every quasi-Wajsberg* algebra
`W : Type u` is representable as a subdirect product of linear quasi-Wajsberg* algebras
`(L i)_{i : ι}` in `Type u`, with `Function.Injective ψ` and every coordinate projection
`fun w ↦ ψ w i` surjective. -/
theorem exists_subdirect_linear_quasiWajsbergStar_embedding.{u} (W : Type u)
    [QuasiWajsbergStarAlgebra W] :
    ∃ (ι : Type u) (L : ι → Type u) (_ : ∀ i, QuasiWajsbergStarAlgebra (L i)),
      (∀ i, IsQuasiWajsbergStarLinear (L i)) ∧
      ∃ ψ : QuasiWajsbergStarHom W (∀ i : ι, L i),
        Function.Injective ψ ∧ ∀ i : ι, Function.Surjective (fun w ↦ ψ w i) := by
  obtain ⟨ι, _, M, instM, _, hLinProd, ψ₀, hinj₀⟩ := exists_linear_prod_tauQuotient_embedding W
  let _ := instM
  let S (i : ι) : QuasiWajsbergStarSubalgebra (M i × (tauCon W).Quotient) :=
    QuasiWajsbergStarSubalgebra.range ((qwsProjHom i).comp ψ₀)
  let L : ι → Type u := fun i ↦ S i
  let instL (i : ι) : QuasiWajsbergStarAlgebra (L i) :=
    (S i).instQuasiWajsbergStarAlgebraSubtype
  let _ := instL
  let coord (i : ι) : QuasiWajsbergStarHom W (L i) :=
    { toFun w := ⟨ψ₀ w i, ⟨w, by simp⟩⟩
      map_qwsOne' := Subtype.ext (congrFun ψ₀.map_qwsOne i)
      map_qwsNeg' w := Subtype.ext (congrFun (ψ₀.map_qwsNeg w) i)
      map_qwsPos' w := Subtype.ext (congrFun (ψ₀.map_qwsPos w) i)
      map_qwsNegPart' w := Subtype.ext (congrFun (ψ₀.map_qwsNegPart w) i)
      map_qwsImp' w₁ w₂ := Subtype.ext (congrFun (ψ₀.map_qwsImp w₁ w₂) i) }
  let ψ : QuasiWajsbergStarHom W (∀ i : ι, L i) := qwsPiHom coord
  refine ⟨ι, L, instL,
    fun i ↦ quasiWajsbergStarSubalgebra_isQuasiWajsbergStarLinear (S i) (hLinProd i),
    ψ, ?_, ?_⟩
  · intro w₁ w₂ h
    refine hinj₀ (funext fun i ↦ ?_)
    have hi : ψ w₁ i = ψ w₂ i := congrFun h i
    simp only [ψ, qwsPiHom_apply] at hi
    exact congrArg Subtype.val hi
  · intro i y
    obtain ⟨w, hw⟩ := y.2
    simp only [QuasiWajsbergStarHom.comp_apply, qwsProjHom_apply] at hw
    refine ⟨w, ?_⟩
    simp only [ψ, qwsPiHom_apply]
    exact Subtype.ext hw

end Papers.arxiv_2503_14081
