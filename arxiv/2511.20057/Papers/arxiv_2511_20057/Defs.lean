module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geertrui Van de Voorde, Ferdinando Zullo, "On the weight distribution of linear sets with
complementary weights and related constructions", arXiv:2511.20057 (v1),
https://arxiv.org/abs/2511.20057v1. Original paper copyright (c) 2025 Geertrui Van de Voorde,
Ferdinando Zullo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.MinimumSize

import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Definitions and Building Blocks for Linear Sets with Complementary Weights

Foundational projective-line coordinates, complementary-weight predicates, quadratic-extension
linearized graph subspaces $S_{f, \xi}$, and linear-set weight enumerator polynomials used
throughout the formalization of `arxiv:2511.20057` (*"On the weight distribution of linear sets
with complementary weights and related constructions"* by Geertrui Van de Voorde and Ferdinando
Zullo, `arXiv:2511.20057v1`).

## Main declarations

* `Papers.arxiv_2511_20057.ptInfty`, `Papers.arxiv_2511_20057.ptZero`,
  `Papers.arxiv_2511_20057.ptOne`, `Papers.arxiv_2511_20057.ptSlash`: standard projective
  points $\langle(0, 1)\rangle$, $\langle(1, 0)\rangle$, $\langle(\xi, 1)\rangle$, and
  $\langle(1, \alpha)\rangle$ in $\mathbb{P}_E(E \times E)$, together with coordinatization and
  collision lemmas.
* `Papers.arxiv_2511_20057.HasComplementaryWeights`: predicate asserting that a linear set
  $L_U$ admits two distinct points whose weights sum to $\dim_F U$, with automatic satisfaction for
  $U = S \times T$ ($S, T \ne \bot$).
* `Papers.arxiv_2511_20057.prodSubmoduleEquiv`: canonical $F$-linear equivalence
  `↥(S.prod T) ≃ₗ[F] S × T`.
* `Papers.arxiv_2511_20057.offsetGraphMap`, `Papers.arxiv_2511_20057.offsetGraphSubmodule`,
  `Papers.arxiv_2511_20057.exists_notMem_range_and_eq_offsetGraphSubmodule`: the
  quadratic-extension subspace $S_{f, \xi} = \{u + \xi f(u) \mid u \in K\} \le E$ for
  $f : K \to_F K$ and $\xi \in E \setminus K$, and universal existence of such a presentation for
  every $[K : F]$-dimensional $F$-subspace of $E$.
* `Papers.arxiv_2511_20057.linearSetWeightEnum`: the weight enumerator polynomial
  $W_{L_U}(X) = \sum_{P \in L_U} X^{w_{L_U}(P)} \in \mathbb{N}[X]$, with coefficient and
  evaluation APIs and $\mathrm{GL}_E$-invariance.

## Source correspondence

* `main.tex` (Section 1 Preliminaries and Section 3):
  standard $\mathbb{P}(1, q^n)$ coordinates, complementary-weights predicate, $S_{f, \xi}$,
  and weight enumerators.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20057

open scoped LinearAlgebra.Projectivization
open Polynomial Projectivization

/-! ### 1. Standard Projective-Line Points in `ℙ E (E × E)` -/

section StandardPoints

variable (E : Type*) [Field E]

/-- The point at infinity $\langle (0, 1) \rangle_E$ on $\mathbb{P}_E(E \times E)$. -/
def ptInfty : ℙ E (E × E) :=
  mk E ((0 : E), (1 : E)) (by simp)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.ptInfty`. -/
theorem ptInfty_def : ptInfty E = mk E ((0 : E), (1 : E)) (by simp) := by
  rfl

/-- The zero point $\langle (1, 0) \rangle_E$ on the projective line $\mathbb{P}_E(E \times E)$. -/
def ptZero : ℙ E (E × E) :=
  mk E ((1 : E), (0 : E)) (by simp)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.ptZero`. -/
theorem ptZero_def : ptZero E = mk E ((1 : E), (0 : E)) (by simp) := by
  rfl

variable {E}

/-- The point $\langle (\xi, 1) \rangle_E$ on the projective line $\mathbb{P}_E(E \times E)$. -/
def ptOne (ξ : E) : ℙ E (E × E) :=
  mk E (ξ, (1 : E)) (by simp)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.ptOne`. -/
theorem ptOne_def (ξ : E) : ptOne ξ = mk E (ξ, (1 : E)) (by simp) := by
  rfl

/-- The point $\langle (1, \alpha) \rangle_E$ on the projective line $\mathbb{P}_E(E \times E)$. -/
def ptSlash (α : E) : ℙ E (E × E) :=
  mk E ((1 : E), α) (by simp)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.ptSlash`. -/
theorem ptSlash_def (α : E) : ptSlash α = mk E ((1 : E), α) (by simp) := by
  rfl

/-- $\langle (0, 1) \rangle_E \ne \langle (1, 0) \rangle_E$. -/
@[simp]
theorem ptInfty_ne_ptZero : ptInfty E ≠ ptZero E := by
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
  have h0 : c * 0 = 1 := by simpa using congrArg Prod.snd hc
  simp at h0

/-- $\langle (1, 0) \rangle_E \ne \langle (0, 1) \rangle_E$. -/
@[simp]
theorem ptZero_ne_ptInfty : ptZero E ≠ ptInfty E :=
  (ptInfty_ne_ptZero (E := E)).symm

/-- Every point $\langle (\xi, 1) \rangle_E$ is distinct from $\langle (1, 0) \rangle_E$. -/
@[simp]
theorem ptOne_ne_ptZero (ξ : E) : ptOne ξ ≠ ptZero E := by
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
  have h1 : c * 0 = 1 := by simpa using (congrArg Prod.snd hc).symm
  simp at h1

/-- $\langle (1, 0) \rangle_E$ is distinct from every point $\langle (\xi, 1) \rangle_E$. -/
@[simp]
theorem ptZero_ne_ptOne (ξ : E) : ptZero E ≠ ptOne ξ :=
  (ptOne_ne_ptZero ξ).symm

/-- Injectivity of $\xi \mapsto \langle (\xi, 1) \rangle_E$. -/
@[simp]
theorem ptOne_inj {ξ₁ ξ₂ : E} : ptOne ξ₁ = ptOne ξ₂ ↔ ξ₁ = ξ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
  have hc1 : c = 1 := by simpa using congrArg Prod.snd hc
  simpa [hc1] using (congrArg Prod.fst hc).symm

/-- Every point $\langle (1, \alpha) \rangle_E$ is distinct from $\langle (0, 1) \rangle_E$. -/
@[simp]
theorem ptSlash_ne_ptInfty (α : E) : ptSlash α ≠ ptInfty E := by
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
  have h1 : c * 0 = 1 := by simpa using (congrArg Prod.fst hc).symm
  simp at h1

/-- $\langle (0, 1) \rangle_E$ is distinct from every point $\langle (1, \alpha) \rangle_E$. -/
@[simp]
theorem ptInfty_ne_ptSlash (α : E) : ptInfty E ≠ ptSlash α :=
  (ptSlash_ne_ptInfty α).symm

/-- Injectivity of $\alpha \mapsto \langle (1, \alpha) \rangle_E$. -/
@[simp]
theorem ptSlash_inj {α₁ α₂ : E} : ptSlash α₁ = ptSlash α₂ ↔ α₁ = α₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
  have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
  simpa [hc1] using (congrArg Prod.snd hc).symm

/-- $\langle (0, 1) \rangle_E$ equals `ptInfty E`. -/
@[simp]
theorem ptOne_zero_eq_ptInfty : ptOne (0 : E) = ptInfty E := by
  rfl

/-- $\langle (1, 0) \rangle_E$ equals `ptZero E`. -/
@[simp]
theorem ptSlash_zero_eq_ptZero : ptSlash (0 : E) = ptZero E := by
  rfl

/-- Coordinate comparison
$\langle (\xi, 1) \rangle_E = \langle (1, \alpha) \rangle_E \iff \xi \alpha = 1$. -/
theorem ptOne_eq_ptSlash_iff (ξ α : E) : ptOne ξ = ptSlash α ↔ ξ * α = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
    have h1 : c = ξ := by simpa using congrArg Prod.fst hc
    have h2 : c * α = 1 := by simpa using congrArg Prod.snd hc
    rwa [h1] at h2
  · exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨ξ, Prod.ext (by simp) (by simp [h])⟩

/-- Every point of $\mathbb{P}_E(E \times E)$ distinct from $\langle (1, 0) \rangle_E$ has the form
$\langle (\xi, 1) \rangle_E$ for a unique $\xi \in E$. -/
theorem exists_ptOne_eq_of_ne_ptZero {P : ℙ E (E × E)} (hP : P ≠ ptZero E) :
    ∃ ξ : E, ptOne ξ = P := by
  induction P using ind with | h v hv =>
  rcases v with ⟨a, b⟩
  have hb0 : b ≠ 0 := fun hb ↦ by
    subst hb
    exact hP ((mk_eq_mk_iff' E _ _ hv _).mpr ⟨a, Prod.ext (by simp) (by simp)⟩)
  exact ⟨a * b⁻¹, (mk_eq_mk_iff' E _ _ _ hv).mpr
    ⟨b⁻¹, Prod.ext (by simp [mul_comm]) (by simp [inv_mul_cancel₀ hb0])⟩⟩

/-- Every point of $\mathbb{P}_E(E \times E)$ distinct from $\langle (0, 1) \rangle_E$ has the form
$\langle (1, \alpha) \rangle_E$ for a unique $\alpha \in E$. -/
theorem exists_ptSlash_eq_of_ne_ptInfty {P : ℙ E (E × E)} (hP : P ≠ ptInfty E) :
    ∃ α : E, ptSlash α = P := by
  induction P using ind with | h v hv =>
  rcases v with ⟨a, b⟩
  have ha0 : a ≠ 0 := fun ha ↦ by
    subst ha
    exact hP ((mk_eq_mk_iff' E _ _ hv _).mpr ⟨b, Prod.ext (by simp) (by simp)⟩)
  exact ⟨a⁻¹ * b, (mk_eq_mk_iff' E _ _ _ hv).mpr
    ⟨a⁻¹, Prod.ext (by simp [inv_mul_cancel₀ ha0]) (by simp)⟩⟩

end StandardPoints

/-! ### 2. Linear Sets with Complementary Weights -/

section ComplementaryWeights

variable (E : Type*) [Field E] {F : Type*} [Field F] [Algebra F E]

/-- An $F$-linear set `linearSet E U` in $\mathbb{P}_E(E \times E)$ has *complementary weights*
if there exist two distinct points $P \ne Q$ of `linearSet E U` whose weights sum to
`Module.finrank F U`. -/
def HasComplementaryWeights (U : Submodule F (E × E)) : Prop :=
  ∃ P Q : ℙ E (E × E),
    P ∈ linearSet E U ∧ Q ∈ linearSet E U ∧ P ≠ Q ∧
      linearSetWeight E U P + linearSetWeight E U Q = Module.finrank F U

/-- Definitional unfolding of `Papers.arxiv_2511_20057.HasComplementaryWeights`. -/
theorem hasComplementaryWeights_def (U : Submodule F (E × E)) :
    HasComplementaryWeights E U =
      (∃ P Q : ℙ E (E × E),
        P ∈ linearSet E U ∧ Q ∈ linearSet E U ∧ P ≠ Q ∧
          linearSetWeight E U P + linearSetWeight E U Q = Module.finrank F U) := by
  rfl

/-- Characterization of `Papers.arxiv_2511_20057.HasComplementaryWeights`. -/
@[simp, grind =]
theorem hasComplementaryWeights_iff {U : Submodule F (E × E)} :
    HasComplementaryWeights E U ↔
      ∃ P Q : ℙ E (E × E),
        P ∈ linearSet E U ∧ Q ∈ linearSet E U ∧ P ≠ Q ∧
          linearSetWeight E U P + linearSetWeight E U Q = Module.finrank F U := by
  rfl

variable {E}

/-- Canonical $F$-linear isomorphism `↥(S.prod T) ≃ₗ[F] S × T`. -/
def prodSubmoduleEquiv (S T : Submodule F E) : ↥(S.prod T) ≃ₗ[F] S × T where
  toFun p := (⟨p.1.1, (Submodule.mem_prod.mp p.2).1⟩, ⟨p.1.2, (Submodule.mem_prod.mp p.2).2⟩)
  invFun st := ⟨(st.1.1, st.2.1), Submodule.mem_prod.mpr ⟨st.1.2, st.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Evaluation formula for `prodSubmoduleEquiv`. -/
@[simp, grind =]
theorem prodSubmoduleEquiv_apply (S T : Submodule F E) (p : ↥(S.prod T)) :
    prodSubmoduleEquiv S T p =
      (⟨p.1.1, (Submodule.mem_prod.mp p.2).1⟩, ⟨p.1.2, (Submodule.mem_prod.mp p.2).2⟩) := by
  rfl

/-- Inverse evaluation formula for `prodSubmoduleEquiv`. -/
@[simp, grind =]
theorem prodSubmoduleEquiv_symm_apply (S T : Submodule F E) (st : S × T) :
    (prodSubmoduleEquiv S T).symm st =
      ⟨(st.1.1, st.2.1), Submodule.mem_prod.mpr ⟨st.1.2, st.2.2⟩⟩ := by
  rfl

/-- The weight of `ptZero E` in `linearSet E (S.prod T)` equals `Module.finrank F S`. -/
@[simp]
theorem linearSetWeight_prod_ptZero (S T : Submodule F E) :
    linearSetWeight E (S.prod T) (ptZero E) = Module.finrank F S := by
  rw [linearSetWeight_def, ptZero_def, submodule_mk]
  let e : ↥(((E ∙ ((1 : E), (0 : E))).restrictScalars F) ⊓ S.prod T) ≃ₗ[F] S :=
    { toFun := fun p ↦ ⟨p.1.1, (Submodule.mem_prod.mp p.2.2).1⟩
      invFun := fun s ↦ ⟨(s.1, 0), ⟨by
        change (s.1, (0 : E)) ∈ E ∙ ((1 : E), (0 : E))
        rw [Submodule.mem_span_singleton]
        exact ⟨s.1, Prod.ext (by simp) (by simp)⟩, Submodule.mem_prod.mpr ⟨s.2, T.zero_mem⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx.1
        have hy : y = 0 := by simpa using (congrArg Prod.snd hc).symm
        exact Subtype.ext (Prod.ext rfl hy.symm)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact e.finrank_eq

/-- The weight of `ptInfty E` in `linearSet E (S.prod T)` equals `Module.finrank F T`. -/
@[simp]
theorem linearSetWeight_prod_ptInfty (S T : Submodule F E) :
    linearSetWeight E (S.prod T) (ptInfty E) = Module.finrank F T := by
  rw [linearSetWeight_def, ptInfty_def, submodule_mk]
  let e : ↥(((E ∙ ((0 : E), (1 : E))).restrictScalars F) ⊓ S.prod T) ≃ₗ[F] T :=
    { toFun := fun p ↦ ⟨p.1.2, (Submodule.mem_prod.mp p.2.2).2⟩
      invFun := fun t ↦ ⟨(0, t.1), ⟨by
        change ((0 : E), t.1) ∈ E ∙ ((0 : E), (1 : E))
        rw [Submodule.mem_span_singleton]
        exact ⟨t.1, Prod.ext (by simp) (by simp)⟩, Submodule.mem_prod.mpr ⟨S.zero_mem, t.2⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx.1
        have hx0 : x = 0 := by simpa using (congrArg Prod.fst hc).symm
        exact Subtype.ext (Prod.ext hx0.symm rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact e.finrank_eq

/-- Membership of `ptZero E` in `linearSet E (S.prod T)`. -/
theorem ptZero_mem_linearSet_prod_iff (S T : Submodule F E) :
    ptZero E ∈ linearSet E (S.prod T) ↔ S ≠ ⊥ := by
  rw [ptZero_def, mk_mem_linearSet_iff]
  refine ⟨fun ⟨c, hc0, hmem⟩ ↦ ?_, fun hS ↦ ?_⟩
  · intro hbot
    rw [Prod.smul_mk, smul_eq_mul, mul_one, Submodule.mem_prod, hbot, Submodule.mem_bot] at hmem
    exact hc0 hmem.1
  · obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    exact ⟨s, hs0, by simpa [Submodule.mem_prod, T.zero_mem] using hs⟩

/-- Membership of `ptInfty E` in `linearSet E (S.prod T)`. -/
theorem ptInfty_mem_linearSet_prod_iff (S T : Submodule F E) :
    ptInfty E ∈ linearSet E (S.prod T) ↔ T ≠ ⊥ := by
  rw [ptInfty_def, mk_mem_linearSet_iff]
  refine ⟨fun ⟨c, hc0, hmem⟩ ↦ ?_, fun hT ↦ ?_⟩
  · intro hbot
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, Submodule.mem_prod, hbot,
      Submodule.mem_bot] at hmem
    exact hc0 hmem.2
  · obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    exact ⟨t, ht0, by simpa [Submodule.mem_prod, S.zero_mem] using ht⟩

/-- Every product subspace `S.prod T` with $S \ne \bot$ and $T \ne \bot$ defines a linear set
with complementary weights. -/
theorem hasComplementaryWeights_prod {S T : Submodule F E} [Module.Finite F S] [Module.Finite F T]
    (hS : S ≠ ⊥) (hT : T ≠ ⊥) :
    HasComplementaryWeights E (S.prod T) := by
  refine ⟨ptZero E, ptInfty E, (ptZero_mem_linearSet_prod_iff S T).mpr hS,
    (ptInfty_mem_linearSet_prod_iff S T).mpr hT, ptZero_ne_ptInfty, ?_⟩
  rw [linearSetWeight_prod_ptZero, linearSetWeight_prod_ptInfty,
    (prodSubmoduleEquiv S T).finrank_eq, Module.finrank_prod]

end ComplementaryWeights

/-! ### 3. Quadratic-Extension Graph Subspaces $S_{f, \xi}$ -/

section OffsetGraphSubmodule

variable {F K E : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- The $F$-linear embedding $K \to_F E$ sending $u \mapsto u + \xi f(u)$, whose image is
$S_{f, \xi} \le E$. -/
def offsetGraphMap (f : K →ₗ[F] K) (ξ : E) : K →ₗ[F] E where
  toFun u := algebraMap K E u + ξ * algebraMap K E (f u)
  map_add' u₁ u₂ := by
    simp only [map_add, mul_add]
    ring
  map_smul' c u := by
    change algebraMap K E (c • u) + ξ * algebraMap K E (f (c • u)) =
      c • (algebraMap K E u + ξ * algebraMap K E (f u))
    rw [map_smul f c u, Algebra.smul_def (R := F) (A := K) c u,
      Algebra.smul_def (R := F) (A := K) c (f u),
      Algebra.smul_def (R := F) (A := E) c, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply F K E]
    ring

/-- Explicit unfolding of `Papers.arxiv_2511_20057.offsetGraphMap`. -/
theorem offsetGraphMap_def (f : K →ₗ[F] K) (ξ : E) (u : K) :
    offsetGraphMap f ξ u = algebraMap K E u + ξ * algebraMap K E (f u) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2511_20057.offsetGraphMap`. -/
@[simp, grind =]
theorem offsetGraphMap_apply (f : K →ₗ[F] K) (ξ : E) (u : K) :
    offsetGraphMap f ξ u = algebraMap K E u + ξ * algebraMap K E (f u) := by
  rfl

/-- The $F$-subspace $S_{f, \xi} = \{u + \xi f(u) \mid u \in K\} \le E$. -/
def offsetGraphSubmodule (f : K →ₗ[F] K) (ξ : E) : Submodule F E :=
  LinearMap.range (offsetGraphMap f ξ)

/-- Explicit unfolding of `Papers.arxiv_2511_20057.offsetGraphSubmodule`. -/
theorem offsetGraphSubmodule_def (f : K →ₗ[F] K) (ξ : E) :
    offsetGraphSubmodule f ξ = LinearMap.range (offsetGraphMap f ξ) := by
  rfl

/-- Membership characterization for $S_{f, \xi}$. -/
@[simp, grind =]
theorem mem_offsetGraphSubmodule_iff {f : K →ₗ[F] K} {ξ z : E} :
    z ∈ offsetGraphSubmodule f ξ ↔
      ∃ u : K, algebraMap K E u + ξ * algebraMap K E (f u) = z := by
  rfl

/-- When $\xi \notin K$, the map $u \mapsto u + \xi f(u)$ is injective on $K$. -/
theorem offsetGraphMap_injective {f : K →ₗ[F] K} {ξ : E}
    (hξ : ξ ∉ Set.range (algebraMap K E)) :
    Function.Injective (offsetGraphMap f ξ) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [offsetGraphMap_apply] at hu
  have hli : LinearIndependent K ![(1 : E), ξ] :=
    (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap K E).mpr hξ
  have hcomb : u • (1 : E) + f u • ξ = 0 := by
    simpa [Algebra.smul_def, mul_comm ξ] using hu
  have hc := Fintype.linearIndependent_iff.mp hli ![u, f u]
    (by simpa [Fin.sum_univ_two] using hcomb)
  exact hc 0

/-- When $\xi \notin K$, $\dim_F(S_{f, \xi}) = [K : F]$. -/
theorem finrank_offsetGraphSubmodule {f : K →ₗ[F] K} {ξ : E}
    (hξ : ξ ∉ Set.range (algebraMap K E)) :
    Module.finrank F (offsetGraphSubmodule f ξ) = Module.finrank F K := by
  rw [offsetGraphSubmodule_def, LinearMap.finrank_range_of_inj (offsetGraphMap_injective hξ)]

/-- Whenever $E / K$ is a finite quadratic extension ($\dim_K E = 2$) of finite fields over $F$,
every $[K : F]$-dimensional $F$-subspace $S' \le E$ has the form $S_{f, \xi}$ for some
$\xi \in E \setminus K$ and $f : K \to_F K$. -/
theorem exists_notMem_range_and_eq_offsetGraphSubmodule [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) {S' : Submodule F E}
    (hS' : Module.finrank F S' = Module.finrank F K) :
    ∃ (ξ : E) (_ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K),
      S' = offsetGraphSubmodule f ξ := by
  classical
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdK : FiniteDimensional F K := Module.Finite.of_finite
  have hfdE : FiniteDimensional K E := Module.Finite.of_finite
  have hfdS' : Module.Finite F S' := Module.Finite.of_finite
  have ht_pos : 0 < Module.finrank F K := Module.finrank_pos
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hcard_K : Nat.card K = Nat.card F ^ Module.finrank F K :=
    Module.natCard_eq_pow_finrank (K := F) (V := K)
  have hle_sum : (linearSet K S').ncard ≤
      ∑ i ∈ Finset.range (Module.finrank F K), Nat.card F ^ i := by
    simpa [hS'] using ncard_linearSet_le_sum_pow (E := K) S'
  have hsum_lt : ∑ i ∈ Finset.range (Module.finrank F K), Nat.card F ^ i <
      Nat.card F ^ Module.finrank F K := by
    have hmul : (Nat.card F - 1) * ∑ i ∈ Finset.range (Module.finrank F K), Nat.card F ^ i =
        Nat.card F ^ Module.finrank F K - 1 := by
      zify [Nat.le_of_lt (Finite.one_lt_card (α := F)),
        Nat.one_le_pow (Module.finrank F K) (Nat.card F) (by omega)]
      rw [mul_comm, geom_sum_mul]
    have h1 : 1 * ∑ i ∈ Finset.range (Module.finrank F K), Nat.card F ^ i ≤
        (Nat.card F - 1) * ∑ i ∈ Finset.range (Module.finrank F K), Nat.card F ^ i :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow_pos : 0 < Nat.card F ^ Module.finrank F K := pow_pos (by omega) _
    omega
  have hcard_univ : (Set.univ : Set (ℙ K E)).ncard = Nat.card F ^ Module.finrank F K + 1 := by
    rw [ncard_univ_eq_qSum, hKE, qSum_succ, qSum_one, pow_one, add_comm, hcard_K]
  have hunion_lt :
      ((linearSet K S') ∪ {mk K (1 : E) one_ne_zero}).ncard < (Set.univ : Set (ℙ K E)).ncard := by
    have hle := Set.ncard_union_le (linearSet K S') {mk K (1 : E) one_ne_zero}
    rw [Set.ncard_singleton] at hle
    omega
  have hex_P : ∃ P : ℙ K E, P ∉ (linearSet K S') ∪ {mk K (1 : E) one_ne_zero} := by
    by_contra! hall
    have huniv : (linearSet K S') ∪ {mk K (1 : E) one_ne_zero} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hall
    rw [huniv] at hunion_lt
    exact lt_irrefl _ hunion_lt
  obtain ⟨P, hP⟩ := hex_P
  let ξ : E := P.rep
  have hξ_ne1 : P ≠ mk K (1 : E) one_ne_zero := fun h ↦ hP (Or.inr h)
  have hξ_not_mem : ξ ∉ Set.range (algebraMap K E) := by
    rintro ⟨c, hc⟩
    have hmk : mk K ξ P.rep_ne_zero = mk K (1 : E) one_ne_zero :=
      (mk_eq_mk_iff' K _ _ P.rep_ne_zero one_ne_zero).mpr ⟨c, by
        rw [Algebra.smul_def, mul_one, hc]⟩
    exact hξ_ne1 (P.mk_rep.symm.trans hmk)
  have hξ_not_L : P ∉ linearSet K S' := fun h ↦ hP (Or.inl h)
  let b : Module.Basis (Fin 2) K E := TauCeti.quadraticExtensionBasis K E hξ_not_mem hKE
  let π₀ : S' →ₗ[F] K :=
    { toFun := fun s ↦ b.repr s.1 0
      map_add' := fun s₁ s₂ ↦ by simp [map_add]
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply, SetLike.val_smul, ← algebraMap_smul K c (s : E), map_smul,
          Finsupp.smul_apply, algebraMap_smul] }
  let π₁ : S' →ₗ[F] K :=
    { toFun := fun s ↦ b.repr s.1 1
      map_add' := fun s₁ s₂ ↦ by simp [map_add]
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply, SetLike.val_smul, ← algebraMap_smul K c (s : E), map_smul,
          Finsupp.smul_apply, algebraMap_smul] }
  have hπ₀_inj : Function.Injective π₀ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    let d : K := b.repr s.1 1
    have hsum := (b.sum_repr s.1).symm
    rw [Fin.sum_univ_two, TauCeti.quadraticExtensionBasis_zero,
      TauCeti.quadraticExtensionBasis_one] at hsum
    have hs0 : b.repr s.1 0 = 0 := hs
    rw [hs0, zero_smul, zero_add] at hsum
    by_contra hs_ne
    have hs_val_ne : (s : E) ≠ 0 := fun h0 ↦ hs_ne (Subtype.ext h0)
    have hd_ne : d ≠ 0 := by
      rintro h0
      rw [show b.repr s.1 1 = d from rfl, h0, zero_smul] at hsum
      exact hs_val_ne hsum
    have hmem : P ∈ linearSet K S' := by
      rw [← P.mk_rep]
      exact (mk_mem_linearSet_iff P.rep_ne_zero).mpr ⟨d, hd_ne, by
        have hsd : d • ξ = s.1 := hsum.symm
        change d • P.rep ∈ S'
        rw [hsd]
        exact s.2⟩
    exact hξ_not_L hmem
  have hπ₀_bij : Function.Bijective π₀ :=
    ⟨hπ₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hS').mp hπ₀_inj⟩
  let e₀ : S' ≃ₗ[F] K := LinearEquiv.ofBijective π₀ hπ₀_bij
  let f : K →ₗ[F] K := π₁.comp e₀.symm.toLinearMap
  refine ⟨ξ, hξ_not_mem, f, ?_⟩
  ext z
  rw [mem_offsetGraphSubmodule_iff]
  refine ⟨fun hz ↦ ⟨e₀ ⟨z, hz⟩, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  · have heq := (b.sum_repr z).symm
    rw [Fin.sum_univ_two, TauCeti.quadraticExtensionBasis_zero,
      TauCeti.quadraticExtensionBasis_one] at heq
    have h0 : b.repr z 0 = e₀ ⟨z, hz⟩ := rfl
    have h1 : b.repr z 1 = f (e₀ ⟨z, hz⟩) := by
      change π₁ ⟨z, hz⟩ = π₁ (e₀.symm (e₀ ⟨z, hz⟩))
      rw [e₀.symm_apply_apply]
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm _ ξ] at heq
    exact heq.symm
  · let s : S' := e₀.symm u
    have hs0 : b.repr s.1 0 = u := e₀.apply_symm_apply u
    have hs1 : b.repr s.1 1 = f u := rfl
    have heq := (b.sum_repr s.1).symm
    rw [Fin.sum_univ_two, TauCeti.quadraticExtensionBasis_zero,
      TauCeti.quadraticExtensionBasis_one, hs0, hs1, Algebra.smul_def, Algebra.smul_def,
      mul_one, mul_comm _ ξ] at heq
    rw [← hu, ← heq]
    exact s.2

end OffsetGraphSubmodule

/-! ### 4. Weight Enumerator Polynomial of a Linear Set -/

section WeightEnumerator

variable (E : Type*) [Field E] {F V W : Type*} [Field F] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- The weight enumerator polynomial
$W_{L_U}(X) = \sum_{P \in L_U} X^{w_{L_U}(P)} \in \mathbb{N}[X]$
of a finite linear set `linearSet E U`. -/
noncomputable def linearSetWeightEnum (U : Submodule F V) [Finite V] : ℕ[X] :=
  ∑ P ∈ (Set.toFinite (linearSet E U)).toFinset, Polynomial.X ^ linearSetWeight E U P

/-- Explicit unfolding of `Papers.arxiv_2511_20057.linearSetWeightEnum`. -/
theorem linearSetWeightEnum_def (U : Submodule F V) [Finite V] :
    linearSetWeightEnum E U =
      ∑ P ∈ (Set.toFinite (linearSet E U)).toFinset, Polynomial.X ^ linearSetWeight E U P := by
  rfl

variable {E}

/-- The `w`-th coefficient of `linearSetWeightEnum E U` counts the points of `linearSet E U` of
exact weight `w` for `1 ≤ w`, and vanishes at `w = 0`. -/
@[simp, grind =]
theorem coeff_linearSetWeightEnum (U : Submodule F V) [Finite V] [Module.Finite F U] (w : ℕ) :
    (linearSetWeightEnum E U).coeff w =
      if w = 0 then 0 else {P ∈ linearSet E U | linearSetWeight E U P = w}.ncard := by
  classical
  rw [linearSetWeightEnum_def, finsetSum_coeff]
  simp_rw [coeff_X_pow, eq_comm (a := w)]
  have hsum : (∑ P ∈ (Set.toFinite (linearSet E U)).toFinset,
      if linearSetWeight E U P = w then 1 else 0) =
      ((Set.toFinite (linearSet E U)).toFinset.filter (fun P ↦ linearSetWeight E U P = w)).card :=
    (Finset.card_filter _ _).symm
  rw [hsum]
  split_ifs with hw0
  · subst hw0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP
    have hmem : P ∈ linearSet E U := (Set.Finite.mem_toFinset _).mp hP
    exact ((linearSetWeight_pos_iff_mem_linearSet U P).mpr hmem).ne'
  · have hsub_fin : {P | P ∈ linearSet E U ∧ linearSetWeight E U P = w}.Finite :=
      (Set.toFinite (linearSet E U)).subset fun _ h ↦ h.1
    have hcard_eq :
        ((Set.toFinite (linearSet E U)).toFinset.filter (fun P ↦ linearSetWeight E U P = w)).card =
          hsub_fin.toFinset.card := by
      congr 1
      ext P
      simp
    rw [hcard_eq, ← Set.ncard_eq_toFinset_card _ hsub_fin]

/-- Standard grouped expansion $W_{L_U}(X) = \sum_{w = 1}^{\dim_F U} A_w X^w$ of the weight
enumerator of a linear set. -/
theorem linearSetWeightEnum_eq_sum_Icc (U : Submodule F V) [Finite V] [Module.Finite F U] :
    linearSetWeightEnum E U =
      ∑ w ∈ Finset.Icc 1 (Module.finrank F U),
        Polynomial.C {P ∈ linearSet E U | linearSetWeight E U P = w}.ncard * Polynomial.X ^ w := by
  ext w
  rw [coeff_linearSetWeightEnum, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · rw [ite_eq_right (fun h ↦ (hw0 h).elim)]
    by_cases hwle : w ≤ Module.finrank F U
    · rw [Finset.sum_eq_single w]
      · simp
      · intro b _ hbw; simp [hbw.symm]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, hwle⟩)).elim
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hbw : b ≠ w := fun h ↦ hwle (h ▸ (Finset.mem_Icc.mp hb).2)
        simp [hbw.symm]]
      have hsub_fin : {P ∈ linearSet E U | linearSetWeight E U P = w}.Finite :=
        (Set.toFinite (linearSet E U)).subset fun _ h ↦ h.1
      rw [Set.ncard_eq_zero hsub_fin, Set.eq_empty_iff_forall_notMem]
      rintro P ⟨_, hPw⟩
      exact hwle (hPw ▸ linearSetWeight_le_finrank_submodule U P)

/-- Evaluating `linearSetWeightEnum E U` at `1` yields the cardinality `(linearSet E U).ncard`. -/
@[simp]
theorem eval_one_linearSetWeightEnum (U : Submodule F V) [Finite V] :
    (linearSetWeightEnum E U).eval 1 = (linearSet E U).ncard := by
  rw [linearSetWeightEnum_def]
  change (Polynomial.evalRingHom 1)
    (∑ P ∈ (Set.toFinite (linearSet E U)).toFinset, Polynomial.X ^ linearSetWeight E U P) = _
  rw [map_sum]
  simp only [coe_evalRingHom, eval_pow, eval_X, one_pow, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Invariance of `linearSetWeightEnum` under $E$-linear isomorphisms $e : V \simeq_E W$. -/
theorem linearSetWeightEnum_map_linearEquiv (e : V ≃ₗ[E] W) (U : Submodule F V)
    [Finite V] [Finite W] :
    linearSetWeightEnum E (U.map (e.restrictScalars F).toLinearMap) =
      linearSetWeightEnum E U := by
  classical
  rw [linearSetWeightEnum_def, linearSetWeightEnum_def]
  refine Finset.sum_bij (fun Q _ ↦ (mapEquiv e).symm Q) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Set.Finite.mem_toFinset] at hQ ⊢
    rw [← linearSet_map_linearEquiv] at hQ
    obtain ⟨P, hPU, rfl⟩ := hQ
    simpa only [Equiv.symm_apply_apply] using hPU
  · intro Q₁ _ Q₂ _ h
    exact (mapEquiv e).symm.injective h
  · intro P hP
    rw [Set.Finite.mem_toFinset] at hP
    refine ⟨mapEquiv e P, (Set.Finite.mem_toFinset _).mpr ?_, (mapEquiv e).symm_apply_apply P⟩
    rw [← linearSet_map_linearEquiv]
    exact Set.mem_image_of_mem _ hP
  · intro Q hQ
    rw [Set.Finite.mem_toFinset] at hQ
    rw [← linearSet_map_linearEquiv] at hQ
    obtain ⟨P, _, rfl⟩ := hQ
    rw [Equiv.symm_apply_apply, linearSetWeight_map_linearEquiv]

end WeightEnumerator

end Papers.arxiv_2511_20057
