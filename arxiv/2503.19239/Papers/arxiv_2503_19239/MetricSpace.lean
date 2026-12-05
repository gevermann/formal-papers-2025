module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, Hong Liu, Guiying Yan,
   "Isodiametric inequality for vector spaces", arXiv:2503.19239,
   https://arxiv.org/abs/2503.19239. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The Subspace Metric Space, $q$-Hamming Graph, Orthogonal-Complement Isometry, and Shift Bound

Formalization of the metric and duality preliminaries from Section 1 and Subsections 2.1–2.2 of
Jiaqi Liao, Hong Liu, and Guiying Yan, *Isodiametric inequality for vector spaces*
(`main.tex`), under standard Lean axioms over `Mathlib` and
`PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount`.

## Main declarations

- **Subspace distance and metric properties** (`namespace Submodule`):
  - `Submodule.subspaceDist`, `Submodule.subspaceDist_def`: subspace distance
    $\Delta(A, B) = \dim_F(A \sqcup B) - \dim_F(A \sqcap B)$ over any division ring $F$.
  - `Submodule.subspaceDist_add_two_mul_inf`, `Submodule.subspaceDist_eq_add_sub_two_mul`,
    `Submodule.subspaceDist_self`, `Submodule.subspaceDist_comm`,
    `Submodule.subspaceDist_eq_zero_iff`, `Submodule.subspaceDist_le_finrank`,
    `Submodule.subspaceDist_eq_of_le`, `Submodule.natAbs_sub_finrank_le_subspaceDist`,
    `Submodule.subspaceDist_map_linearEquiv`, `Submodule.subspaceDist_triangle`:
    Grassmann identity, metric axioms, dimension-difference bound, linear-equivalence invariance,
    and triangle inequality.
- **The $q$-Hamming graph and graph-metric equality** (`namespace SimpleGraph`):
  - `SimpleGraph.qHammingGraph`, `SimpleGraph.qHammingGraph_def`, `SimpleGraph.qHammingGraph_adj`,
    `SimpleGraph.qHammingGraph_adj_iff_subspaceDist_eq_one`, `SimpleGraph.qHammingGraph_connected`,
    `SimpleGraph.edist_qHammingGraph`, `SimpleGraph.dist_qHammingGraph`,
    `SimpleGraph.qHammingGraphIsoOfLinearEquiv`: the $q$-Hamming graph on subspaces,
    adjacency characterization $\Delta(A, B) = 1$, connectedness, identification of graph distance
    with `Submodule.subspaceDist`, and functorial isomorphism under linear equivalences.
- **Orthogonal complement and dual-annihilator isometries** (`namespace Submodule`):
  - `Submodule.dotOrthoCompl`, `Submodule.dotOrthoCompl_def`, `Submodule.mem_dotOrthoCompl_iff`,
    `Submodule.dotOrthoCompl_dotOrthoCompl`, `Submodule.dotOrthoComplEquiv`,
    `Submodule.dotOrthoComplEquiv_apply`, `Submodule.dotOrthoComplEquiv_symm_apply`,
    `Submodule.finrank_dotOrthoCompl`, `Submodule.dotOrthoCompl_inf`,
    `Submodule.dotOrthoCompl_sup`, `Submodule.subspaceDist_dotOrthoCompl`,
    `Submodule.dotOrthoCompl_isometry`: characteristic-free dot-product orthogonal complement on
    $F^n$, involution, dimension, lattice anti-homomorphism, and $\Delta$-isometry.
  - `Submodule.subspaceDist_dualAnnihilator`, `Submodule.finrank_dualAnnihilator`,
    `Submodule.dualAnnihilator_injective`: coordinate-free dual-annihilator counterparts on any
    finite-dimensional vector space.
- **Diameter, dimension span, slices, support, and minimal shift** (`namespace Submodule`):
  - `Submodule.subspaceDiam`, `Submodule.subspaceDiam_def`, `Submodule.subspaceDiam_empty`,
    `Submodule.subspaceDiam_le_iff`, `Submodule.subspaceDist_le_subspaceDiam`,
    `Submodule.subspaceDiam_le_finrank`, `Submodule.subspaceDiam_dotOrthoCompl_image`,
    `Submodule.subspaceDiam_dualAnnihilator_image`, `Submodule.exists_subspaceDist_eq_subspaceDiam`:
    subspace diameter and attainability.
  - `Submodule.dimSpan`, `Submodule.dimSpan_def`, `Submodule.dimSpan_empty`,
    `Submodule.dimSpan_le_iff`, `Submodule.natAbs_sub_finrank_le_dimSpan`,
    `Submodule.dimSpan_le_subspaceDiam`, `Submodule.dimSpan_dotOrthoCompl_image`,
    `Submodule.dimSpan_dualAnnihilator_image`: dimension span $D(\mathcal{F})$.
  - `Submodule.dimSlice`, `Submodule.dimSlice_def`, `Submodule.mem_dimSlice_iff`,
    `Submodule.natCard_eq_sum_dimSlice`, `Submodule.natCard_dimSlice_le_qBinom`,
    `Submodule.natCard_dimSlice_dualAnnihilator_image`: dimension slices $\mathcal{F}(i)$ and
    Gaussian $q$-binomial cardinality bounds.
  - `Submodule.dimSupp`, `Submodule.dimSupp_def`, `Submodule.mem_dimSupp_iff`,
    `Submodule.dimSupp_subset_Iic_finrank`, `Submodule.dimSupp_dotOrthoCompl_image`,
    `Submodule.dimSupp_dualAnnihilator_image`: dimension support $\mathrm{supp}(\mathcal{F})$.
  - `Submodule.minShift`, `Submodule.minShift_def`, `Submodule.minShift_spec`,
    `Submodule.two_mul_minShift_le_of_le`, `Submodule.minShift_le_half_sub`,
    `Submodule.minShift_le_div_two`, `Submodule.exists_dual_supp_subset_Icc`,
    `Submodule.exists_dual_minSupp_le`: minimal shift $m_{\mathcal{F}}$, half-codimension upper
    bounds, and coordinate-free dual shift existence helpers.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 199–205): `SimpleGraph.qHammingGraph`, `Submodule.dimSlice`,
    `Submodule.natCard_dimSlice_le_qBinom`.
  - Subsection 2.1, Eq. `\label{eq:dist}`: `Submodule.subspaceDist`,
    `Submodule.subspaceDist_add_two_mul_inf`, `Submodule.subspaceDist_eq_add_sub_two_mul`.
  - Subsection 2.1, `\label{triangle_inequality}`: `Submodule.subspaceDist_triangle`.
  - Subsection 2.1, `\label{lem:metric}`: `SimpleGraph.dist_qHammingGraph`,
    `SimpleGraph.edist_qHammingGraph`.
  - Subsection 2.2, `\label{lem:isometry}`: `Submodule.dotOrthoCompl`,
    `Submodule.subspaceDist_dotOrthoCompl`, `Submodule.dotOrthoCompl_isometry`,
    `Submodule.subspaceDist_dualAnnihilator`.
  - Subsection 2.2, `\label{lem:min}`: `Submodule.subspaceDiam`, `Submodule.dimSpan`,
    `Submodule.dimSupp`, `Submodule.minShift`, `Submodule.two_mul_minShift_le_of_le`,
    `Submodule.minShift_le_half_sub`, `Submodule.minShift_le_div_two`.

-/

@[expose] public section

namespace Papers.arxiv_2503_19239

section SubspaceDistance

namespace Submodule

open _root_.Submodule

section DivisionRing

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- The subspace distance $\Delta(A, B) := \dim_F(A \sqcup B) - \dim_F(A \sqcap B)$ between two
$F$-subspaces $A, B \le V$. -/
noncomputable def subspaceDist (A B : Submodule F V) : ℕ :=
  Module.finrank F ↥(A ⊔ B) - Module.finrank F ↥(A ⊓ B)

/-- Definitional unfolding of `Submodule.subspaceDist`. -/
theorem subspaceDist_def (A B : Submodule F V) :
    subspaceDist A B = Module.finrank F ↥(A ⊔ B) - Module.finrank F ↥(A ⊓ B) :=
  rfl

/-- The subspace distance from a subspace to itself is zero. -/
@[simp, grind =]
theorem subspaceDist_self (A : Submodule F V) : subspaceDist A A = 0 := by
  rw [subspaceDist_def, sup_idem, inf_idem, Nat.sub_self]

/-- The subspace distance is symmetric: $\Delta(A, B) = \Delta(B, A)$. -/
theorem subspaceDist_comm (A B : Submodule F V) : subspaceDist A B = subspaceDist B A := by
  rw [subspaceDist_def, subspaceDist_def, sup_comm, inf_comm]

/-- For nested subspaces $A \le B$, the subspace distance equals $\dim_F B - \dim_F A$. -/
theorem subspaceDist_eq_of_le {A B : Submodule F V} (h : A ≤ B) :
    subspaceDist A B = Module.finrank F B - Module.finrank F A := by
  rw [subspaceDist_def, sup_of_le_right h, inf_of_le_left h]

/-- Linear equivalences preserve the subspace distance:
$\Delta(e(A), e(B)) = \Delta(A, B)$. -/
theorem subspaceDist_map_linearEquiv (e : V ≃ₗ[F] W) (A B : Submodule F V) :
    subspaceDist (A.map e.toLinearMap) (B.map e.toLinearMap) = subspaceDist A B := by
  have hsup : A.map e.toLinearMap ⊔ B.map e.toLinearMap = (A ⊔ B).map e.toLinearMap :=
    (Submodule.map_sup A B e.toLinearMap).symm
  have hinf : A.map e.toLinearMap ⊓ B.map e.toLinearMap = (A ⊓ B).map e.toLinearMap :=
    (Submodule.map_inf e.toLinearMap e.injective).symm
  rw [subspaceDist_def, subspaceDist_def, hsup, hinf,
    LinearEquiv.finrank_map_eq e (A ⊔ B), LinearEquiv.finrank_map_eq e (A ⊓ B)]

end DivisionRing

section FiniteDimensional

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Additive Grassmann identity for subspace distance in a finite-dimensional vector space:
$\Delta(A, B) + 2 \dim_F(A \sqcap B) = \dim_F A + \dim_F B$. -/
theorem subspaceDist_add_two_mul_inf (A B : Submodule F V) :
    subspaceDist A B + 2 * Module.finrank F ↥(A ⊓ B) =
      Module.finrank F A + Module.finrank F B := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono inf_le_sup
  rw [subspaceDist_def]
  omega

/-- Subtractive Grassmann identity for subspace distance in a finite-dimensional vector space:
$\Delta(A, B) = \dim_F A + \dim_F B - 2 \dim_F(A \sqcap B)$. -/
theorem subspaceDist_eq_add_sub_two_mul (A B : Submodule F V) :
    subspaceDist A B =
      Module.finrank F A + Module.finrank F B - 2 * Module.finrank F ↥(A ⊓ B) := by
  have hadd := subspaceDist_add_two_mul_inf A B
  omega

/-- Positive definiteness of subspace distance in a finite-dimensional vector space:
$\Delta(A, B) = 0$ if and only if $A = B$. -/
theorem subspaceDist_eq_zero_iff {A B : Submodule F V} : subspaceDist A B = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ subspaceDist_self A⟩
  have hle : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono inf_le_sup
  have heq : Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F ↥(A ⊓ B) := by
    rw [subspaceDist_def] at h0
    omega
  have hinf_eq_sup : A ⊓ B = A ⊔ B :=
    Submodule.eq_of_le_of_finrank_le inf_le_sup heq
  exact le_antisymm
    (le_sup_left.trans (hinf_eq_sup.symm.le.trans inf_le_right))
    (le_sup_right.trans (hinf_eq_sup.symm.le.trans inf_le_left))

/-- In a finite-dimensional vector space $V$, every subspace distance is at most $\dim_F V$. -/
theorem subspaceDist_le_finrank (A B : Submodule F V) :
    subspaceDist A B ≤ Module.finrank F V := by
  rw [subspaceDist_def]
  exact (Nat.sub_le _ _).trans (Submodule.finrank_le (A ⊔ B))

/-- In a finite-dimensional vector space, the absolute difference of dimensions is bounded by the
subspace distance: $|\dim_F A - \dim_F B| \le \Delta(A, B)$. -/
theorem natAbs_sub_finrank_le_subspaceDist (A B : Submodule F V) :
    Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) ≤ subspaceDist A B := by
  have h1 : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F A := Submodule.finrank_mono inf_le_left
  have h2 : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F B := Submodule.finrank_mono inf_le_right
  have hadd := subspaceDist_add_two_mul_inf A B
  omega

/-- Triangle inequality for the subspace distance in a finite-dimensional vector space:
$\Delta(A, C) \le \Delta(A, B) + \Delta(B, C)$. -/
theorem subspaceDist_triangle (A B C : Submodule F V) :
    subspaceDist A C ≤ subspaceDist A B + subspaceDist B C := by
  have hAB := subspaceDist_add_two_mul_inf A B
  have hBC := subspaceDist_add_two_mul_inf B C
  have hAC := subspaceDist_add_two_mul_inf A C
  have hABC := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) (B ⊓ C)
  have hsup : Module.finrank F ↥((A ⊓ B) ⊔ (B ⊓ C)) ≤ Module.finrank F B :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_left)
  have hinf : Module.finrank F ↥((A ⊓ B) ⊓ (B ⊓ C)) ≤ Module.finrank F ↥(A ⊓ C) :=
    Submodule.finrank_mono
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  omega

end FiniteDimensional

end Submodule

end SubspaceDistance

section QHammingGraph

namespace SimpleGraph

open _root_.SimpleGraph

section Defs

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

variable (F V) in
/-- The $q$-Hamming graph on the subspaces of an $F$-vector space $V$, where two subspaces $A, B$
are adjacent if one is contained in the other with codimension $1$. -/
def qHammingGraph : SimpleGraph (Submodule F V) where
  Adj (A B : Submodule F V) :=
    (A ≤ B ∧ Module.finrank F B = Module.finrank F A + 1) ∨
      (B ≤ A ∧ Module.finrank F A = Module.finrank F B + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

/-- Definitional characterization of the adjacency relation of `SimpleGraph.qHammingGraph`. -/
theorem qHammingGraph_def :
    (qHammingGraph F V).Adj = fun (A B : Submodule F V) ↦
      (A ≤ B ∧ Module.finrank F B = Module.finrank F A + 1) ∨
        (B ≤ A ∧ Module.finrank F A = Module.finrank F B + 1) :=
  rfl

/-- Characterization of adjacency in `SimpleGraph.qHammingGraph`. -/
@[simp, grind =]
theorem qHammingGraph_adj (A B : Submodule F V) :
    (qHammingGraph F V).Adj A B ↔
      (A ≤ B ∧ Module.finrank F B = Module.finrank F A + 1) ∨
        (B ≤ A ∧ Module.finrank F A = Module.finrank F B + 1) :=
  Iff.rfl

/-- Any linear equivalence $e : V \simeq_F W$ induces an isomorphism between the corresponding
$q$-Hamming graphs. -/
def qHammingGraphIsoOfLinearEquiv (e : V ≃ₗ[F] W) :
    qHammingGraph F V ≃g qHammingGraph F W where
  toFun := Submodule.map e.toLinearMap
  invFun := Submodule.map e.symm.toLinearMap
  left_inv A := by
    ext x
    simp
  right_inv B := by
    ext y
    simp
  map_rel_iff' {A B} := by
    dsimp only [Equiv.coe_fn_mk]
    simp only [qHammingGraph_adj, Submodule.map_le_map_iff_of_injective e.injective,
      LinearEquiv.finrank_map_eq]

/-- Forward action of `SimpleGraph.qHammingGraphIsoOfLinearEquiv` on a subspace. -/
@[simp]
theorem qHammingGraphIsoOfLinearEquiv_apply (e : V ≃ₗ[F] W) (A : Submodule F V) :
    qHammingGraphIsoOfLinearEquiv e A = A.map e.toLinearMap :=
  rfl

/-- Inverse action of `SimpleGraph.qHammingGraphIsoOfLinearEquiv` on a subspace. -/
@[simp]
theorem qHammingGraphIsoOfLinearEquiv_symm_apply (e : V ≃ₗ[F] W) (B : Submodule F W) :
    (qHammingGraphIsoOfLinearEquiv e).symm B = B.map e.symm.toLinearMap :=
  rfl

end Defs

section Metric

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Two subspaces of a finite-dimensional vector space are adjacent in `SimpleGraph.qHammingGraph`
if and only if their subspace distance equals $1$. -/
theorem qHammingGraph_adj_iff_subspaceDist_eq_one (A B : Submodule F V) :
    (qHammingGraph F V).Adj A B ↔ Submodule.subspaceDist A B = 1 := by
  constructor
  · rintro (⟨hAB, hdim⟩ | ⟨hBA, hdim⟩)
    · rw [Submodule.subspaceDist_eq_of_le hAB, hdim]
      omega
    · rw [Submodule.subspaceDist_comm, Submodule.subspaceDist_eq_of_le hBA, hdim]
      omega
  · intro h1
    have hinf_le_A : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F A :=
      Submodule.finrank_mono inf_le_left
    have hA_le_sup : Module.finrank F A ≤ Module.finrank F ↥(A ⊔ B) :=
      Submodule.finrank_mono le_sup_left
    have hinf_le_B : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F B :=
      Submodule.finrank_mono inf_le_right
    have hB_le_sup : Module.finrank F B ≤ Module.finrank F ↥(A ⊔ B) :=
      Submodule.finrank_mono le_sup_right
    have hle_inf_sup : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F ↥(A ⊔ B) :=
      Submodule.finrank_mono inf_le_sup
    rw [Submodule.subspaceDist_def] at h1
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hsplit : Module.finrank F A = Module.finrank F ↥(A ⊓ B) ∨
        Module.finrank F A = Module.finrank F ↥(A ⊓ B) + 1 := by omega
    rcases hsplit with hA | hA
    · have hinfA : A ⊓ B = A := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      exact Or.inl ⟨hinfA ▸ inf_le_right, by omega⟩
    · have hsupA : A = A ⊔ B := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
      exact Or.inr ⟨hsupA ▸ le_sup_right, by omega⟩

private lemma exists_walk_length_eq_sub_of_le :
    ∀ (d : ℕ) {A B : Submodule F V}, A ≤ B →
      Module.finrank F B - Module.finrank F A = d →
      ∃ p : (qHammingGraph F V).Walk A B, p.length = d
  | 0, A, B, hAB, hdim => by
    have hle : Module.finrank F B ≤ Module.finrank F A := by omega
    obtain rfl := Submodule.eq_of_le_of_finrank_le hAB hle
    exact ⟨Walk.nil, rfl⟩
  | d + 1, A, B, hAB, hdim => by
    have hnot : ¬ B ≤ A := fun hBA ↦ by
      have hle := Submodule.finrank_mono hBA
      omega
    obtain ⟨v, hvB, hvA⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    let A' := A ⊔ F ∙ v
    have hAA' : A ≤ A' := le_sup_left
    have hA'B : A' ≤ B := sup_le hAB (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvB))
    have hdimA' : Module.finrank F A' = Module.finrank F A + 1 :=
      Submodule.finrank_sup_span_singleton hvA
    have hadj : (qHammingGraph F V).Adj A A' := Or.inl ⟨hAA', hdimA'⟩
    have hrem : Module.finrank F B - Module.finrank F A' = d := by
      have hleB := Submodule.finrank_mono hA'B
      omega
    obtain ⟨p, hp⟩ := exists_walk_length_eq_sub_of_le d hA'B hrem
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

private lemma subspaceDist_le_walk_length {A B : Submodule F V}
    (p : (qHammingGraph F V).Walk A B) :
    Submodule.subspaceDist A B ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have h1 : Submodule.subspaceDist u v = 1 :=
      (qHammingGraph_adj_iff_subspaceDist_eq_one u v).mp hadj
    have htri := Submodule.subspaceDist_triangle u v w
    rw [h1] at htri
    simp only [Walk.length_cons]
    omega

end Metric

/-- In a finite-dimensional vector space, `SimpleGraph.qHammingGraph` is connected. -/
theorem qHammingGraph_connected (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : (qHammingGraph F V).Connected := by
  refine ⟨fun A B ↦ ?_⟩
  obtain ⟨pA, -⟩ := exists_walk_length_eq_sub_of_le
    (Module.finrank F A - Module.finrank F ↥(A ⊓ B)) (inf_le_left : A ⊓ B ≤ A) rfl
  obtain ⟨pB, -⟩ := exists_walk_length_eq_sub_of_le
    (Module.finrank F B - Module.finrank F ↥(A ⊓ B)) (inf_le_right : A ⊓ B ≤ B) rfl
  exact ⟨pA.reverse.append pB⟩

/-- In a finite-dimensional vector space, the graph distance in `SimpleGraph.qHammingGraph` equals
the subspace distance `Submodule.subspaceDist`. -/
theorem dist_qHammingGraph {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A B : Submodule F V) :
    (qHammingGraph F V).dist A B = Submodule.subspaceDist A B := by
  apply le_antisymm
  · obtain ⟨pA, hpA⟩ := exists_walk_length_eq_sub_of_le
      (Module.finrank F A - Module.finrank F ↥(A ⊓ B)) (inf_le_left : A ⊓ B ≤ A) rfl
    obtain ⟨pB, hpB⟩ := exists_walk_length_eq_sub_of_le
      (Module.finrank F B - Module.finrank F ↥(A ⊓ B)) (inf_le_right : A ⊓ B ≤ B) rfl
    have hle := SimpleGraph.dist_le (pA.reverse.append pB)
    have hlen : (pA.reverse.append pB).length = Submodule.subspaceDist A B := by
      have h1 : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F A :=
        Submodule.finrank_mono inf_le_left
      have h2 : Module.finrank F ↥(A ⊓ B) ≤ Module.finrank F B :=
        Submodule.finrank_mono inf_le_right
      have hsub := Submodule.subspaceDist_eq_add_sub_two_mul A B
      rw [Walk.length_append, Walk.length_reverse, hpA, hpB]
      omega
    exact hlen ▸ hle
  · obtain ⟨p, hp⟩ := (qHammingGraph_connected F V).exists_walk_length_eq_dist A B
    exact hp ▸ subspaceDist_le_walk_length p

/-- In a finite-dimensional vector space, the extended graph distance in
`SimpleGraph.qHammingGraph` equals the coerced subspace distance. -/
theorem edist_qHammingGraph {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A B : Submodule F V) :
    (qHammingGraph F V).edist A B = (Submodule.subspaceDist A B : ℕ∞) := by
  have hreach := (qHammingGraph_connected F V) A B
  rw [← hreach.coe_dist_eq_edist, dist_qHammingGraph]

end SimpleGraph

end QHammingGraph

section OrthogonalComplementAndDual

namespace Submodule

open _root_.Submodule

section DualAnnihilator

/-- In any vector space over a field $F$, `Submodule.dualAnnihilator` is injective on
subspaces. -/
theorem dualAnnihilator_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    Function.Injective (Submodule.dualAnnihilator (R := F) (M := V)) :=
  fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h

section FiniteDimensional

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- In a finite-dimensional vector space $V$ over a field $F$, the dual annihilator of a subspace
$U \le V$ has dimension $\dim_F V - \dim_F U$. -/
theorem finrank_dualAnnihilator (U : Submodule F V) :
    Module.finrank F U.dualAnnihilator = Module.finrank F V - Module.finrank F U := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

/-- In a finite-dimensional vector space $V$ over a field $F$, `Submodule.dualAnnihilator` is an
isometry for `Submodule.subspaceDist`. -/
theorem subspaceDist_dualAnnihilator (U₁ U₂ : Submodule F V) :
    subspaceDist U₁.dualAnnihilator U₂.dualAnnihilator = subspaceDist U₁ U₂ := by
  rw [subspaceDist_def, ← Subspace.dualAnnihilator_inf_eq, ← Submodule.dualAnnihilator_sup_eq,
    finrank_dualAnnihilator, finrank_dualAnnihilator, subspaceDist_def]
  have h1 : Module.finrank F ↥(U₁ ⊓ U₂) ≤ Module.finrank F ↥(U₁ ⊔ U₂) :=
    Submodule.finrank_mono inf_le_sup
  have h2 : Module.finrank F ↥(U₁ ⊔ U₂) ≤ Module.finrank F V :=
    Submodule.finrank_le (U₁ ⊔ U₂)
  omega

end FiniteDimensional

end DualAnnihilator

section DotOrthoCompl

variable {F : Type*} [Field F] {n : ℕ}

/-- The orthogonal complement of a subspace $W \le F^n$ with respect to the standard dot product
$\langle v, w \rangle = \sum_{i=1}^n v_i w_i$, valid in every characteristic. -/
def dotOrthoCompl (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v : Fin n → F | ∀ w ∈ W, dotProduct v w = 0}
  add_mem' hx hy w hw := by rw [add_dotProduct, hx w hw, hy w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' c v hv w hw := by rw [smul_dotProduct, hv w hw, smul_zero]

/-- Definitional carrier characterization of `Submodule.dotOrthoCompl`. -/
theorem dotOrthoCompl_def (W : Submodule F (Fin n → F)) :
    (dotOrthoCompl W : Set (Fin n → F)) = {v : Fin n → F | ∀ w ∈ W, dotProduct v w = 0} :=
  rfl

/-- Membership characterization of `Submodule.dotOrthoCompl`. -/
@[simp, grind =]
theorem mem_dotOrthoCompl_iff {W : Submodule F (Fin n → F)} {v : Fin n → F} :
    v ∈ dotOrthoCompl W ↔ ∀ w ∈ W, dotProduct v w = 0 :=
  Iff.rfl

private lemma dotOrthoCompl_eq_map_dualAnnihilator (W : Submodule F (Fin n → F)) :
    dotOrthoCompl W =
      W.dualAnnihilator.map (dotProductEquiv F (Fin n)).symm.toLinearMap := by
  ext v
  rw [mem_dotOrthoCompl_iff, Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨dotProductEquiv F (Fin n) v, (Submodule.mem_dualAnnihilator _).mpr hv, ?_⟩
    exact (dotProductEquiv F (Fin n)).symm_apply_apply v
  · rintro ⟨φ, hφ, rfl⟩ w hw
    have hφ' := (Submodule.mem_dualAnnihilator _).mp hφ w hw
    exact (congr_arg (fun ψ : Module.Dual F (Fin n → F) ↦ ψ w)
      ((dotProductEquiv F (Fin n)).apply_symm_apply φ)).trans hφ'

/-- The dimension of the dot-product orthogonal complement of $W \le F^n$ is $n - \dim_F W$. -/
theorem finrank_dotOrthoCompl (W : Submodule F (Fin n → F)) :
    Module.finrank F (dotOrthoCompl W) = n - Module.finrank F W := by
  rw [dotOrthoCompl_eq_map_dualAnnihilator, LinearEquiv.finrank_map_eq,
    finrank_dualAnnihilator, Module.finrank_fin_fun]

/-- Taking the dot-product orthogonal complement twice in $F^n$ recovers the original subspace. -/
@[simp]
theorem dotOrthoCompl_dotOrthoCompl (W : Submodule F (Fin n → F)) :
    dotOrthoCompl (dotOrthoCompl W) = W := by
  have hle : W ≤ dotOrthoCompl (dotOrthoCompl W) := by
    intro w hw v hv
    rw [dotProduct_comm]
    exact (mem_dotOrthoCompl_iff.mp hv) w hw
  have hdim : Module.finrank F (dotOrthoCompl (dotOrthoCompl W)) ≤ Module.finrank F W := by
    rw [finrank_dotOrthoCompl, finrank_dotOrthoCompl]
    have hW : Module.finrank F W ≤ n :=
      (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun F)
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle hdim).symm

end DotOrthoCompl

/-- The bundled involution $W \mapsto W^\perp$ on subspaces of $F^n$. -/
def dotOrthoComplEquiv (F : Type*) [Field F] (n : ℕ) :
    Submodule F (Fin n → F) ≃ Submodule F (Fin n → F) where
  toFun := dotOrthoCompl
  invFun := dotOrthoCompl
  left_inv := dotOrthoCompl_dotOrthoCompl
  right_inv := dotOrthoCompl_dotOrthoCompl

/-- Forward application of `Submodule.dotOrthoComplEquiv`. -/
@[simp]
theorem dotOrthoComplEquiv_apply {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    dotOrthoComplEquiv F n W = dotOrthoCompl W :=
  rfl

/-- Inverse application of `Submodule.dotOrthoComplEquiv`. -/
@[simp]
theorem dotOrthoComplEquiv_symm_apply {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    (dotOrthoComplEquiv F n).symm W = dotOrthoCompl W :=
  rfl

section DotOrthoComplProps

variable {F : Type*} [Field F] {n : ℕ}

/-- The dot-product orthogonal complement turns intersections into sums:
$(U_1 \sqcap U_2)^\perp = U_1^\perp \sqcup U_2^\perp$. -/
theorem dotOrthoCompl_inf (U₁ U₂ : Submodule F (Fin n → F)) :
    dotOrthoCompl (U₁ ⊓ U₂) = dotOrthoCompl U₁ ⊔ dotOrthoCompl U₂ := by
  rw [dotOrthoCompl_eq_map_dualAnnihilator, Subspace.dualAnnihilator_inf_eq,
    Submodule.map_sup, ← dotOrthoCompl_eq_map_dualAnnihilator,
    ← dotOrthoCompl_eq_map_dualAnnihilator]

/-- The dot-product orthogonal complement turns sums into intersections:
$(U_1 \sqcup U_2)^\perp = U_1^\perp \sqcap U_2^\perp$. -/
theorem dotOrthoCompl_sup (U₁ U₂ : Submodule F (Fin n → F)) :
    dotOrthoCompl (U₁ ⊔ U₂) = dotOrthoCompl U₁ ⊓ dotOrthoCompl U₂ := by
  rw [dotOrthoCompl_eq_map_dualAnnihilator, Submodule.dualAnnihilator_sup_eq,
    Submodule.map_inf _ (LinearEquiv.injective _),
    ← dotOrthoCompl_eq_map_dualAnnihilator, ← dotOrthoCompl_eq_map_dualAnnihilator]

/-- The dot-product orthogonal complement preserves the subspace distance on $F^n$. -/
@[simp]
theorem subspaceDist_dotOrthoCompl (U₁ U₂ : Submodule F (Fin n → F)) :
    subspaceDist (dotOrthoCompl U₁) (dotOrthoCompl U₂) = subspaceDist U₁ U₂ := by
  rw [dotOrthoCompl_eq_map_dualAnnihilator, dotOrthoCompl_eq_map_dualAnnihilator,
    subspaceDist_map_linearEquiv, subspaceDist_dualAnnihilator]

end DotOrthoComplProps

/-- The dot-product orthogonal complement $W \mapsto W^\perp$ is a bijective isometry on the
subspace metric space of $F^n$. -/
theorem dotOrthoCompl_isometry (F : Type*) [Field F] (n : ℕ) :
    Function.Bijective (dotOrthoCompl (F := F) (n := n)) ∧
      ∀ U₁ U₂ : Submodule F (Fin n → F),
        subspaceDist (dotOrthoCompl U₁) (dotOrthoCompl U₂) = subspaceDist U₁ U₂ :=
  ⟨(dotOrthoComplEquiv F n).bijective, subspaceDist_dotOrthoCompl⟩

end Submodule

end OrthogonalComplementAndDual

section DiameterSpanSlicesSupportShift

namespace Submodule

open _root_.Submodule

section DiameterAndSpan

section Defs

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The diameter $\mathrm{diam}(\mathcal{F}) := \sup_{A, B \in \mathcal{F}} \Delta(A, B)$ of a
family $\mathcal{F}$ of $F$-subspaces of $V$, defaulting to $0$ when empty or unbounded. -/
noncomputable def subspaceDiam (ℱ : Set (Submodule F V)) : ℕ :=
  sSup {k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ, subspaceDist A B = k}

/-- Definitional unfolding of `Submodule.subspaceDiam`. -/
theorem subspaceDiam_def (ℱ : Set (Submodule F V)) :
    subspaceDiam ℱ = sSup {k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ, subspaceDist A B = k} :=
  rfl

/-- The diameter of the empty family of subspaces is $0$. -/
@[simp]
theorem subspaceDiam_empty : subspaceDiam (∅ : Set (Submodule F V)) = 0 := by
  simp [subspaceDiam_def]

/-- The dimension span $D(\mathcal{F}) := \sup_{A, B \in \mathcal{F}} |\dim_F A - \dim_F B|$ of
a family $\mathcal{F}$ of $F$-subspaces of $V$. -/
noncomputable def dimSpan (ℱ : Set (Submodule F V)) : ℕ :=
  sSup {k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ, Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) = k}

/-- Definitional unfolding of `Submodule.dimSpan`. -/
theorem dimSpan_def (ℱ : Set (Submodule F V)) :
    dimSpan ℱ =
      sSup {k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ,
        Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) = k} :=
  rfl

/-- The dimension span of the empty family of subspaces is $0$. -/
@[simp]
theorem dimSpan_empty : dimSpan (∅ : Set (Submodule F V)) = 0 := by
  simp [dimSpan_def]

end Defs

section FiniteDimensional

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma bddAbove_subspaceDist_image (ℱ : Set (Submodule F V)) :
    BddAbove {k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ, subspaceDist A B = k} :=
  ⟨Module.finrank F V, fun _ ⟨A, _, B, _, hk⟩ ↦ hk ▸ subspaceDist_le_finrank A B⟩

private lemma bddAbove_natAbs_sub_finrank_image (ℱ : Set (Submodule F V)) :
    BddAbove {k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ,
      Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) = k} := by
  refine ⟨Module.finrank F V, fun _ ⟨A, _, B, _, hk⟩ ↦ ?_⟩
  have hA : Module.finrank F A ≤ Module.finrank F V := Submodule.finrank_le A
  have hB : Module.finrank F B ≤ Module.finrank F V := Submodule.finrank_le B
  omega

/-- Characterization of `Submodule.subspaceDiam ℱ ≤ d` in a finite-dimensional vector space. -/
theorem subspaceDiam_le_iff {ℱ : Set (Submodule F V)} {d : ℕ} :
    subspaceDiam ℱ ≤ d ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, subspaceDist A B ≤ d := by
  rw [subspaceDiam_def]
  constructor
  · intro h A hA B hB
    exact (le_csSup (bddAbove_subspaceDist_image ℱ) ⟨A, hA, B, hB, rfl⟩).trans h
  · intro h
    by_cases hne : ({k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ, subspaceDist A B = k}).Nonempty
    · exact csSup_le hne fun k ⟨A, hA, B, hB, hk⟩ ↦ hk ▸ h A hA B hB
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le d

/-- In a finite-dimensional vector space, the subspace distance between any two members of
$\mathcal{F}$ is at most `Submodule.subspaceDiam ℱ`. -/
theorem subspaceDist_le_subspaceDiam {ℱ : Set (Submodule F V)} {A B : Submodule F V}
    (hA : A ∈ ℱ) (hB : B ∈ ℱ) : subspaceDist A B ≤ subspaceDiam ℱ :=
  (subspaceDiam_le_iff.mp le_rfl) A hA B hB

/-- In a finite-dimensional vector space $V$, the diameter of any family of subspaces is at most
$\dim_F V$. -/
theorem subspaceDiam_le_finrank (ℱ : Set (Submodule F V)) :
    subspaceDiam ℱ ≤ Module.finrank F V :=
  subspaceDiam_le_iff.mpr fun A _ B _ ↦ subspaceDist_le_finrank A B

/-- Any nonempty family of subspaces of a finite-dimensional vector space contains a pair attaining
its subspace diameter. -/
theorem exists_subspaceDist_eq_subspaceDiam {ℱ : Set (Submodule F V)} (hne : ℱ.Nonempty) :
    ∃ A ∈ ℱ, ∃ B ∈ ℱ, subspaceDist A B = subspaceDiam ℱ := by
  obtain ⟨A₀, hA₀⟩ := hne
  have hSne : ({k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ, subspaceDist A B = k}).Nonempty :=
    ⟨0, A₀, hA₀, A₀, hA₀, subspaceDist_self A₀⟩
  exact Nat.sSup_mem hSne (bddAbove_subspaceDist_image ℱ)

/-- Characterization of `Submodule.dimSpan ℱ ≤ d` in a finite-dimensional vector space. -/
theorem dimSpan_le_iff {ℱ : Set (Submodule F V)} {d : ℕ} :
    dimSpan ℱ ≤ d ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) ≤ d := by
  rw [dimSpan_def]
  constructor
  · intro h A hA B hB
    exact (le_csSup (bddAbove_natAbs_sub_finrank_image ℱ) ⟨A, hA, B, hB, rfl⟩).trans h
  · intro h
    by_cases hne : ({k : ℕ | ∃ A ∈ ℱ, ∃ B ∈ ℱ,
        Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) = k}).Nonempty
    · exact csSup_le hne fun k ⟨A, hA, B, hB, hk⟩ ↦ hk ▸ h A hA B hB
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le d

/-- In a finite-dimensional vector space, the absolute difference of dimensions of any two members
of $\mathcal{F}$ is at most `Submodule.dimSpan ℱ`. -/
theorem natAbs_sub_finrank_le_dimSpan {ℱ : Set (Submodule F V)} {A B : Submodule F V}
    (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
    Int.natAbs ((Module.finrank F A : ℤ) - Module.finrank F B) ≤ dimSpan ℱ :=
  (dimSpan_le_iff.mp le_rfl) A hA B hB

/-- In a finite-dimensional vector space, the dimension span is bounded by the subspace diameter:
$D(\mathcal{F}) \le \mathrm{diam}(\mathcal{F})$. -/
theorem dimSpan_le_subspaceDiam (ℱ : Set (Submodule F V)) :
    dimSpan ℱ ≤ subspaceDiam ℱ :=
  dimSpan_le_iff.mpr fun A hA B hB ↦
    (natAbs_sub_finrank_le_subspaceDist A B).trans (subspaceDist_le_subspaceDiam hA hB)

end FiniteDimensional

section DualInvariance

/-- Taking the dot-product orthogonal complement preserves the subspace diameter of a family of
subspaces of $F^n$. -/
theorem subspaceDiam_dotOrthoCompl_image {F : Type*} [Field F] {n : ℕ}
    (ℱ : Set (Submodule F (Fin n → F))) :
    subspaceDiam (dotOrthoCompl '' ℱ) = subspaceDiam ℱ := by
  simp only [subspaceDiam_def]
  congr 1
  ext k
  simp [subspaceDist_dotOrthoCompl]

/-- Taking the dual annihilator preserves the subspace diameter of a family of subspaces in a
finite-dimensional vector space. -/
theorem subspaceDiam_dualAnnihilator_image {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ℱ : Set (Submodule F V)) :
    subspaceDiam (dualAnnihilator '' ℱ) = subspaceDiam ℱ := by
  simp only [subspaceDiam_def]
  congr 1
  ext k
  simp [subspaceDist_dualAnnihilator]

/-- Taking the dot-product orthogonal complement preserves the dimension span of a family of
subspaces of $F^n$. -/
theorem dimSpan_dotOrthoCompl_image {F : Type*} [Field F] {n : ℕ}
    (ℱ : Set (Submodule F (Fin n → F))) :
    dimSpan (dotOrthoCompl '' ℱ) = dimSpan ℱ := by
  simp only [dimSpan_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and]
  simp_rw [finrank_dotOrthoCompl]
  constructor <;> rintro ⟨A, hA, B, hB, rfl⟩ <;> refine ⟨A, hA, B, hB, ?_⟩
  · have hAn : Module.finrank F A ≤ n :=
      (Submodule.finrank_le A).trans_eq (Module.finrank_fin_fun F)
    have hBn : Module.finrank F B ≤ n :=
      (Submodule.finrank_le B).trans_eq (Module.finrank_fin_fun F)
    omega
  · have hAn : Module.finrank F A ≤ n :=
      (Submodule.finrank_le A).trans_eq (Module.finrank_fin_fun F)
    have hBn : Module.finrank F B ≤ n :=
      (Submodule.finrank_le B).trans_eq (Module.finrank_fin_fun F)
    omega

/-- Taking the dual annihilator preserves the dimension span of a family of subspaces in a
finite-dimensional vector space. -/
theorem dimSpan_dualAnnihilator_image {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ℱ : Set (Submodule F V)) :
    dimSpan (dualAnnihilator '' ℱ) = dimSpan ℱ := by
  simp only [dimSpan_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and, finrank_dualAnnihilator]
  constructor <;> rintro ⟨A, hA, B, hB, rfl⟩ <;> refine ⟨A, hA, B, hB, ?_⟩
  · have hAn : Module.finrank F A ≤ Module.finrank F V := Submodule.finrank_le A
    have hBn : Module.finrank F B ≤ Module.finrank F V := Submodule.finrank_le B
    omega
  · have hAn : Module.finrank F A ≤ Module.finrank F V := Submodule.finrank_le A
    have hBn : Module.finrank F B ≤ Module.finrank F V := Submodule.finrank_le B
    omega

end DualInvariance

end DiameterAndSpan

section SlicesAndSupport

section Defs

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The $i$-dimensional slice $\mathcal{F}(i) := \{A \in \mathcal{F} \mid \dim_F A = i\}$ of a
family $\mathcal{F}$ of $F$-subspaces of $V$. -/
def dimSlice (ℱ : Set (Submodule F V)) (i : ℕ) : Set (Submodule F V) :=
  {A ∈ ℱ | Module.finrank F A = i}

/-- Definitional unfolding of `Submodule.dimSlice`. -/
theorem dimSlice_def (ℱ : Set (Submodule F V)) (i : ℕ) :
    dimSlice ℱ i = {A ∈ ℱ | Module.finrank F A = i} :=
  rfl

/-- Membership characterization of `Submodule.dimSlice`. -/
@[simp, grind =]
theorem mem_dimSlice_iff {ℱ : Set (Submodule F V)} {i : ℕ} {A : Submodule F V} :
    A ∈ dimSlice ℱ i ↔ A ∈ ℱ ∧ Module.finrank F A = i :=
  Iff.rfl

/-- The dimension support $\mathrm{supp}(\mathcal{F}) := \{i \in \mathbb{N} \mid \mathcal{F}(i)
\ne \emptyset\}$ of a family $\mathcal{F}$ of $F$-subspaces of $V$. -/
def dimSupp (ℱ : Set (Submodule F V)) : Set ℕ :=
  {i : ℕ | (dimSlice ℱ i).Nonempty}

/-- Definitional unfolding of `Submodule.dimSupp`. -/
theorem dimSupp_def (ℱ : Set (Submodule F V)) :
    dimSupp ℱ = {i : ℕ | (dimSlice ℱ i).Nonempty} :=
  rfl

/-- Membership characterization of `Submodule.dimSupp`. -/
@[simp, grind =]
theorem mem_dimSupp_iff {ℱ : Set (Submodule F V)} {i : ℕ} :
    i ∈ dimSupp ℱ ↔ ∃ A ∈ ℱ, Module.finrank F A = i :=
  Iff.rfl

end Defs

section FiniteDimensional

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every element in the dimension support of a family of subspaces of a finite-dimensional vector
space $V$ is at most $\dim_F V$. -/
theorem dimSupp_subset_Iic_finrank (ℱ : Set (Submodule F V)) :
    dimSupp ℱ ⊆ Set.Iic (Module.finrank F V) := by
  intro i hi
  obtain ⟨A, -, rfl⟩ := mem_dimSupp_iff.mp hi
  exact Submodule.finrank_le A

end FiniteDimensional

section Cardinality

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Partitioning a family $\mathcal{F}$ of subspaces of a finite-dimensional vector space $V$ over
a finite division ring $F$ by dimension yields
$|\mathcal{F}| = \sum_{i = 0}^{\dim_F V} |\mathcal{F}(i)|$. -/
theorem natCard_eq_sum_dimSlice (ℱ : Set (Submodule F V)) :
    Nat.card ℱ = ∑ i ∈ Finset.range (Module.finrank F V + 1), Nat.card (dimSlice ℱ i) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let s : Finset (Submodule F V) := Finset.univ.filter (· ∈ ℱ)
  have hs : Nat.card ℱ = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hs, Finset.card_eq_sum_card_fiberwise
    (f := fun A : Submodule F V ↦ Module.finrank F A)
    (t := Finset.range (Module.finrank F V + 1))
    (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le A)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext A
  simp [s, mem_dimSlice_iff]

/-- Over a finite division ring $F$ of cardinality $q = |F|$, the $i$-dimensional slice of any
family $\mathcal{F}$ of subspaces of $V$ has cardinality at most $\binom{\dim_F V}{i}_q$. -/
theorem natCard_dimSlice_le_qBinom (ℱ : Set (Submodule F V)) (i : ℕ) :
    Nat.card (dimSlice ℱ i) ≤ qBinom (Nat.card F) (Module.finrank F V) i := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hle : Nat.card (dimSlice ℱ i) ≤
      Nat.card {A : Submodule F V // Module.finrank F A = i} :=
    Nat.card_le_card_of_injective
      (fun A : dimSlice ℱ i ↦ (⟨A.1, A.2.2⟩ : {A : Submodule F V // Module.finrank F A = i}))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact hle.trans_eq (Submodule.natCard_finrank_eq (F := F) (V := V) i)

end Cardinality

section DualSlicesAndSupport

/-- For any family $\mathcal{F}$ of subspaces of $F^n$, the dimension support of its
orthogonal-complement image $\mathcal{F}^\perp$ is the reflection of $\mathrm{supp}(\mathcal{F})$
about $n$. -/
theorem dimSupp_dotOrthoCompl_image {F : Type*} [Field F] {n : ℕ}
    (ℱ : Set (Submodule F (Fin n → F))) :
    dimSupp (dotOrthoCompl '' ℱ) = (fun i ↦ n - i) '' dimSupp ℱ := by
  ext i
  simp only [mem_dimSupp_iff, Set.mem_image, exists_exists_and_eq_and]
  simp_rw [finrank_dotOrthoCompl]

/-- For any family $\mathcal{F}$ of subspaces of a finite-dimensional vector space $V$ over a field
$F$, the dimension support of `Submodule.dualAnnihilator '' ℱ` is the reflection of
$\mathrm{supp}(\mathcal{F})$ about $\dim_F V$. -/
theorem dimSupp_dualAnnihilator_image {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ℱ : Set (Submodule F V)) :
    dimSupp (dualAnnihilator '' ℱ) = (fun i ↦ Module.finrank F V - i) '' dimSupp ℱ := by
  ext i
  simp only [mem_dimSupp_iff, Set.mem_image, exists_exists_and_eq_and, finrank_dualAnnihilator]

/-- In a finite-dimensional vector space $V$ over a field $F$, for any $i \le \dim_F V$, the
dual-annihilator image has $(\dim_F V - i)$-slice of the same cardinality as the $i$-slice of
$\mathcal{F}$. -/
theorem natCard_dimSlice_dualAnnihilator_image {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (ℱ : Set (Submodule F V)) {i : ℕ}
    (hi : i ≤ Module.finrank F V) :
    Nat.card (dimSlice (dualAnnihilator '' ℱ) (Module.finrank F V - i)) =
      Nat.card (dimSlice ℱ i) := by
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (fun A : dimSlice ℱ i ↦
      (⟨A.1.dualAnnihilator, ⟨A.1, A.2.1, rfl⟩, by rw [finrank_dualAnnihilator, A.2.2]⟩ :
        dimSlice (dualAnnihilator '' ℱ) (Module.finrank F V - i))) ?_ |>.symm
  constructor
  · intro A B h
    exact Subtype.ext (dualAnnihilator_injective (congr_arg Subtype.val h))
  · rintro ⟨B, ⟨A, hA, rfl⟩, hdim⟩
    have hAn : Module.finrank F A ≤ Module.finrank F V := Submodule.finrank_le A
    rw [finrank_dualAnnihilator] at hdim
    exact ⟨⟨A, hA, by omega⟩, Subtype.ext rfl⟩

end DualSlicesAndSupport

end SlicesAndSupport

section MinShift

/-- For a family $\mathcal{F}$ of subspaces of $F^n$ and $d \in \mathbb{N}$,
`Submodule.minShift ℱ d` is the least $x \in \mathbb{N}$ such that either
$\mathrm{supp}(\mathcal{F}) \subseteq [x, x + d]$ or
$\mathrm{supp}(\mathcal{F}^\perp) \subseteq [x, x + d]$ (defaulting to $0$ when empty). -/
noncomputable def minShift {F : Type*} [Field F] {n : ℕ} (ℱ : Set (Submodule F (Fin n → F)))
    (d : ℕ) : ℕ :=
  sInf {x : ℕ | dimSupp ℱ ⊆ Set.Icc x (x + d) ∨
    dimSupp (dotOrthoCompl '' ℱ) ⊆ Set.Icc x (x + d)}

/-- Definitional unfolding of `Submodule.minShift`. -/
theorem minShift_def {F : Type*} [Field F] {n : ℕ} (ℱ : Set (Submodule F (Fin n → F)))
    (d : ℕ) :
    minShift ℱ d =
      sInf {x : ℕ | dimSupp ℱ ⊆ Set.Icc x (x + d) ∨
        dimSupp (dotOrthoCompl '' ℱ) ⊆ Set.Icc x (x + d)} :=
  rfl

private lemma exists_sInf_dimSupp_subset_Icc {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {d : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) :
    ∃ y : ℕ, dimSupp ℱ ⊆ Set.Icc y (y + d) := by
  by_cases hne : ℱ.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    have hsupp_ne : (dimSupp ℱ).Nonempty := ⟨Module.finrank F A₀, A₀, hA₀, rfl⟩
    let y := sInf (dimSupp ℱ)
    obtain ⟨A, hA, hdimA⟩ := mem_dimSupp_iff.mp (Nat.sInf_mem hsupp_ne)
    refine ⟨y, fun i hi ↦ ⟨Nat.sInf_le hi, ?_⟩⟩
    obtain ⟨B, hB, rfl⟩ := mem_dimSupp_iff.mp hi
    have hdiff := (natAbs_sub_finrank_le_dimSpan hB hA).trans
      ((dimSpan_le_subspaceDiam ℱ).trans hdiam)
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun i hi ↦ ?_⟩
    obtain ⟨A, hA, _⟩ := mem_dimSupp_iff.mp hi
    exact absurd (hne ▸ hA) (Set.notMem_empty A)

private lemma icc_sub_of_subset_icc {n d y : ℕ} (hdn : d ≤ n) {s : Set ℕ}
    (hs : s ⊆ Set.Icc y (y + d)) :
    (fun i ↦ n - i) '' (s ∩ Set.Iic n) ⊆ Set.Icc (n - d - y) (n - d - y + d) := by
  rintro j ⟨i, ⟨hi_s, hi_n⟩, rfl⟩
  obtain ⟨hyi, hiy⟩ := hs hi_s
  refine ⟨?_, ?_⟩
  · rw [Nat.sub_sub, add_comm d y]
    exact Nat.sub_le_sub_left hiy n
  · rcases le_or_gt y (n - d) with hy_le | hy_gt
    · have hadd : n - d - y + d = n - y := by
        rw [← Nat.sub_add_comm hy_le, Nat.sub_add_cancel hdn]
      rw [hadd]
      exact Nat.sub_le_sub_left hyi n
    · have hzero : n - d - y = 0 := Nat.sub_eq_zero_of_le hy_gt.le
      rw [hzero, zero_add]
      dsimp only
      have hle_ny : n - i ≤ n - y := Nat.sub_le_sub_left hyi n
      omega

/-- Specification of `Submodule.minShift`: when $\mathrm{diam}(\mathcal{F}) \le d$, either
$\mathrm{supp}(\mathcal{F})$ or $\mathrm{supp}(\mathcal{F}^\perp)$ is contained in
$[m_{\mathcal{F}}, m_{\mathcal{F}} + d]$. -/
theorem minShift_spec {F : Type*} [Field F] {n d : ℕ}
    {ℱ : Set (Submodule F (Fin n → F))} (hdiam : subspaceDiam ℱ ≤ d) :
    dimSupp ℱ ⊆ Set.Icc (minShift ℱ d) (minShift ℱ d + d) ∨
      dimSupp (dotOrthoCompl '' ℱ) ⊆ Set.Icc (minShift ℱ d) (minShift ℱ d + d) := by
  obtain ⟨y, hy⟩ := exists_sInf_dimSupp_subset_Icc hdiam
  exact Nat.sInf_mem (s := {x : ℕ | dimSupp ℱ ⊆ Set.Icc x (x + d) ∨
    dimSupp (dotOrthoCompl '' ℱ) ⊆ Set.Icc x (x + d)}) ⟨y, Or.inl hy⟩

/-- For any family $\mathcal{F}$ of subspaces of $F^n$ with $\mathrm{diam}(\mathcal{F}) \le d$ and
$d \le n$, $2 m_{\mathcal{F}} \le n - d$. -/
theorem two_mul_minShift_le_of_le {F : Type*} [Field F] {n d : ℕ}
    {ℱ : Set (Submodule F (Fin n → F))} (hdiam : subspaceDiam ℱ ≤ d) (hdn : d ≤ n) :
    2 * minShift ℱ d ≤ n - d := by
  obtain ⟨y, hy⟩ := exists_sInf_dimSupp_subset_Icc hdiam
  rcases le_or_gt (2 * y) (n - d) with hle | hgt
  · have hm : minShift ℱ d ≤ y := Nat.sInf_le (Or.inl hy)
    omega
  · have hsub : dimSupp ℱ ⊆ Set.Iic n := by
      simpa [Module.finrank_fin_fun] using dimSupp_subset_Iic_finrank ℱ
    have hsub_eq : dimSupp (dotOrthoCompl '' ℱ) = (fun i ↦ n - i) '' (dimSupp ℱ ∩ Set.Iic n) := by
      rw [dimSupp_dotOrthoCompl_image, Set.inter_eq_left.mpr hsub]
    have hz : dimSupp (dotOrthoCompl '' ℱ) ⊆ Set.Icc (n - d - y) (n - d - y + d) := by
      rw [hsub_eq]
      exact icc_sub_of_subset_icc hdn hy
    have hm : minShift ℱ d ≤ n - d - y := Nat.sInf_le (Or.inr hz)
    omega

/-- Real-valued bound for `Submodule.minShift`: when $\mathrm{diam}(\mathcal{F}) = d$,
$m_{\mathcal{F}} \le (n - d) / 2$ in $\mathbb{R}$. -/
theorem minShift_le_half_sub {F : Type*} [Field F] {n d : ℕ}
    {ℱ : Set (Submodule F (Fin n → F))} (hdiam : subspaceDiam ℱ = d) :
    (minShift ℱ d : ℝ) ≤ ((n : ℝ) - d) / 2 := by
  have hdn : d ≤ n := hdiam ▸ (subspaceDiam_le_finrank ℱ).trans_eq (Module.finrank_fin_fun F)
  have h2 : 2 * minShift ℱ d ≤ n - d := two_mul_minShift_le_of_le hdiam.le hdn
  have hcast : (2 : ℝ) * (minShift ℱ d : ℝ) ≤ (n : ℝ) - (d : ℝ) := by
    have hle : ((2 * minShift ℱ d : ℕ) : ℝ) ≤ ((n - d : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hdn] at hle
  linarith

/-- Natural-number division bound for `Submodule.minShift`: when $\mathrm{diam}(\mathcal{F}) = d$,
$m_{\mathcal{F}} \le \lfloor (n - d) / 2 \rfloor$. -/
theorem minShift_le_div_two {F : Type*} [Field F] {n d : ℕ}
    {ℱ : Set (Submodule F (Fin n → F))} (hdiam : subspaceDiam ℱ = d) :
    minShift ℱ d ≤ (n - d) / 2 := by
  have hdn : d ≤ n := hdiam ▸ (subspaceDiam_le_finrank ℱ).trans_eq (Module.finrank_fin_fun F)
  have h2 : 2 * minShift ℱ d ≤ n - d := two_mul_minShift_le_of_le hdiam.le hdn
  omega

/-- Coordinate-free dual shift bound: for any family $\mathcal{F}$ of subspaces of a
finite-dimensional vector space $V$ over a field $F$ with $\mathrm{diam}(\mathcal{F}) \le d$ and
$d \le \dim_F V$, there exists $m \in \mathbb{N}$ with $2m \le \dim_F V - d$ such that either
$\mathrm{supp}(\mathcal{F}) \subseteq [m, m + d]$ or
$\mathrm{supp}(\mathrm{dualAnnihilator}''\,\mathcal{F}) \subseteq [m, m + d]$. -/
theorem exists_dual_supp_subset_Icc {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {d : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) (hdn : d ≤ Module.finrank F V) :
    ∃ m : ℕ, 2 * m ≤ Module.finrank F V - d ∧
      (dimSupp ℱ ⊆ Set.Icc m (m + d) ∨
        dimSupp (dualAnnihilator '' ℱ) ⊆ Set.Icc m (m + d)) := by
  obtain ⟨y, hy⟩ := exists_sInf_dimSupp_subset_Icc hdiam
  rcases le_or_gt (2 * y) (Module.finrank F V - d) with hle | hgt
  · exact ⟨y, hle, Or.inl hy⟩
  · have hsub_eq : dimSupp (dualAnnihilator '' ℱ) =
        (fun i ↦ Module.finrank F V - i) '' (dimSupp ℱ ∩ Set.Iic (Module.finrank F V)) := by
      rw [dimSupp_dualAnnihilator_image, Set.inter_eq_left.mpr (dimSupp_subset_Iic_finrank ℱ)]
    refine ⟨Module.finrank F V - d - y, by omega, Or.inr ?_⟩
    rw [hsub_eq]
    exact icc_sub_of_subset_icc hdn hy

/-- Coordinate-free dual minimal-support shift bound: for any nonempty family $\mathcal{F}$ of
subspaces of a finite-dimensional vector space $V$ over a field $F$, there exists $m \in
\mathbb{N}$ with $2m \le \dim_F V - D(\mathcal{F})$ such that either
$m \in \mathrm{supp}(\mathcal{F})$ with
$\mathrm{supp}(\mathcal{F}) \subseteq [m, m + D(\mathcal{F})]$ or
$m \in \mathrm{supp}(\mathrm{dualAnnihilator}''\,\mathcal{F})$ with
$\mathrm{supp}(\mathrm{dualAnnihilator}''\,\mathcal{F}) \subseteq [m, m + D(\mathcal{F})]$. -/
theorem exists_dual_minSupp_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ℱ : Set (Submodule F V)} (hne : ℱ.Nonempty) :
    ∃ m : ℕ, 2 * m ≤ Module.finrank F V - dimSpan ℱ ∧
      ((m ∈ dimSupp ℱ ∧ dimSupp ℱ ⊆ Set.Icc m (m + dimSpan ℱ)) ∨
        (m ∈ dimSupp (dualAnnihilator '' ℱ) ∧
          dimSupp (dualAnnihilator '' ℱ) ⊆ Set.Icc m (m + dimSpan ℱ))) := by
  obtain ⟨A₀, hA₀⟩ := hne
  have hsupp_ne : (dimSupp ℱ).Nonempty := ⟨Module.finrank F A₀, A₀, hA₀, rfl⟩
  have hsupp_bdd : BddAbove (dimSupp ℱ) :=
    ⟨Module.finrank F V, dimSupp_subset_Iic_finrank ℱ⟩
  let a := sInf (dimSupp ℱ)
  let b := sSup (dimSupp ℱ)
  have ha_mem : a ∈ dimSupp ℱ := Nat.sInf_mem hsupp_ne
  have hb_mem : b ∈ dimSupp ℱ := Nat.sSup_mem hsupp_ne hsupp_bdd
  obtain ⟨A, hA, hdimA⟩ := mem_dimSupp_iff.mp ha_mem
  obtain ⟨B, hB, hdimB⟩ := mem_dimSupp_iff.mp hb_mem
  have hab : a ≤ b := Nat.sInf_le hb_mem
  have hbn : b ≤ Module.finrank F V := dimSupp_subset_Iic_finrank ℱ hb_mem
  have hba_le : b - a ≤ dimSpan ℱ := by
    have h := natAbs_sub_finrank_le_dimSpan hB hA
    rw [hdimB, hdimA] at h
    omega
  have hD_le : dimSpan ℱ ≤ b - a := by
    refine dimSpan_le_iff.mpr fun X hX Y hY ↦ ?_
    have hXa : a ≤ Module.finrank F X := Nat.sInf_le (mem_dimSupp_iff.mpr ⟨X, hX, rfl⟩)
    have hXb : Module.finrank F X ≤ b :=
      le_csSup hsupp_bdd (mem_dimSupp_iff.mpr ⟨X, hX, rfl⟩)
    have hYa : a ≤ Module.finrank F Y := Nat.sInf_le (mem_dimSupp_iff.mpr ⟨Y, hY, rfl⟩)
    have hYb : Module.finrank F Y ≤ b :=
      le_csSup hsupp_bdd (mem_dimSupp_iff.mpr ⟨Y, hY, rfl⟩)
    omega
  have hD_eq : b - a = dimSpan ℱ := le_antisymm hba_le hD_le
  rcases le_or_gt (2 * a) (Module.finrank F V - dimSpan ℱ) with hle | hgt
  · refine ⟨a, hle, Or.inl ⟨ha_mem, fun i hi ↦ ?_⟩⟩
    have hai : a ≤ i := Nat.sInf_le hi
    have hib : i ≤ b := le_csSup hsupp_bdd hi
    exact ⟨hai, by omega⟩
  · refine ⟨Module.finrank F V - b, by omega, Or.inr ⟨?_, fun j hj ↦ ?_⟩⟩
    · rw [dimSupp_dualAnnihilator_image]
      exact ⟨b, hb_mem, rfl⟩
    · rw [dimSupp_dualAnnihilator_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      dsimp only
      have hai : a ≤ i := Nat.sInf_le hi
      have hib : i ≤ b := le_csSup hsupp_bdd hi
      have hin : i ≤ Module.finrank F V := dimSupp_subset_Iic_finrank ℱ hi
      exact ⟨by omega, by omega⟩

end MinShift

end Submodule

end DiameterSpanSlicesSupportShift

end Papers.arxiv_2503_19239
