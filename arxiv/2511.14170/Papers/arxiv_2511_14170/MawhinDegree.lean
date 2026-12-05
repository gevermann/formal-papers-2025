module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manuel Sánchez-Cerritos,
   "Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem", arXiv:2511.14170,
   https://arxiv.org/abs/2511.14170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.CompactPerturbation
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import TauCeti.Analysis.Fredholm.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Mawhin's Coincidence Degree Framework for Index-Zero Fredholm Operators

This module formalizes the Gaines–Mawhin coincidence degree framework under standard Lean axioms
for operator equations $L u = N(u)$ between real normed and Banach spaces, where $L : X \to Z$ is a
Fredholm operator of index $0$ and $N : X \to Z$ is $L$-compact on $\overline{\mathcal{O}}$.

## Main declarations

- `Papers.arxiv_2511_14170.MawhinDecomposition`, `MawhinDecomposition.ext`, `restrictedRightInv`,
  `isCompl_ker_ker_projKer`, `isCompl_range_range_projCoker`, `exists_mawhinDecomposition`,
  `exists_mawhinDecomposition_of_finite_ker_coker`, `MawhinDecomposition.ofEquiv`: canonical
  decomposition $(P, Q, K_{P,Q}, \Lambda)$, direct-sum splittings, existence for index-$0$ Fredholm
  operators, and isomorphism specialization.
- `Papers.arxiv_2511_14170.solvable_iff_projCoker_eq_zero`, `coincidence_iff_coupled_system`,
  `mawhinAuxMap`, `mawhinAuxMap_fixed_iff`, `mawhinAuxMap_ofEquiv`: Lyapunov–Schmidt operational
  decomposition and Gaines–Mawhin fixed-point operator.
- `Papers.arxiv_2511_14170.IsLCompactOn`, `IsLCompactHomotopyOn`,
  `isCompactAdmissibleOn_mawhinAuxMap`, `isCompactAdmissibleHomotopyOn_mawhinAuxMap`:
  $L$-compactness and Leray–Schauder compact admissibility.
- `Papers.arxiv_2511_14170.mawhinCoincidenceDegree`, `mawhin_coincidence_theorem`,
  `mawhin_nonresonant_continuation_of_zero_mem`, `mawhin_nonresonant_continuation_of_anchor`,
  `mawhinCoincidenceDegree_zero_openAnnulus_eq_zero`: coincidence degree, existence and homotopy
  theorems, nonresonant and anchored continuation, and the open-annulus degree-$0$ counterexample.

## Source correspondence

Corresponds to `FinalMawhin.tex` (`arXiv:2511.14170v1`):
- Section 4.1 (`\label{sec:mawhinframework}`, lines 636–717) & Section 8.1 (lines 1525–1550):
  `MawhinDecomposition`, `isCompl_ker_ker_projKer`, `isCompl_range_range_projCoker`,
  `restrictedRightInv`, `exists_mawhinDecomposition`,
  `exists_mawhinDecomposition_of_finite_ker_coker`, `MawhinDecomposition.ofEquiv`,
  `isFredholm_and_index_eq_zero_of_equiv`, `solvable_iff_projCoker_eq_zero`,
  `coincidence_iff_coupled_system`, `mawhinAuxMap`, `mawhinAuxMap_fixed_iff`,
  `mawhinAuxMap_ofEquiv`.
- Section 4.2 (lines 719–736): `IsLCompactOn`, `isLCompactOn_ofEquiv_iff`,
  `isCompactAdmissibleOn_mawhinAuxMap`, `IsLCompactHomotopyOn`,
  `isCompactAdmissibleHomotopyOn_mawhinAuxMap`.
- Section 4.3–4.4 (`\label{thm:Mawhin}`, lines 738–795) & Section 8.2 (`\label{eq:mawhin-cond}`,
  lines 1553–1597): `mawhinCoincidenceDegree`, `mawhinCoincidenceDegree_ofEquiv`,
  `exists_coincidence_of_mawhinCoincidenceDegree_ne_zero`, `mawhinCoincidenceDegree_homotopy`,
  `mawhin_coincidence_theorem`, `mawhinCoincidenceDegree_eq_ker_map_of_continuation`.
- Section 4.5 (lines 797–834) & Section 8.3 (lines 1601–1628):
  `mawhin_nonresonant_continuation_of_zero_mem`, `mawhin_nonresonant_continuation_of_anchor`,
  `mawhinCoincidenceDegree_zero_openAnnulus_eq_zero`.

## Formalization Notes

In `arXiv:2511.14170v1`, Section 8.3 (line 1617), on $\Omega_{R,\rho} = \{u : \rho < \|u\| < R\}$
with $0 < \rho < R$ and isomorphism $L : X \xrightarrow{\sim} Z$, the source writes
$\deg(L, \Omega_{R,\rho}, 0) = \deg(I, \Omega_{R,\rho}, 0) = 1$. Since $0 \notin \Omega_{R,\rho}$,
the Leray–Schauder index of the zero map on $\Omega_{R,\rho}$ is $0$ rather than $1$
(`mawhinCoincidenceDegree_zero_openAnnulus_eq_zero`). Degree-$1$ continuation on domains excluding
$0$ holds via the anchored homotopy $H_\lambda(u) = (1 - \lambda) L u_0 + \lambda N(u)$ for
$u_0 \in \mathcal{O}$ (`mawhin_nonresonant_continuation_of_anchor`).
-/

@[expose] public section

namespace Papers.arxiv_2511_14170

section CanonicalDecomposition

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Gaines–Mawhin canonical decomposition for an index-zero Fredholm operator $L : X \to Z$ between
real normed spaces: continuous projections $P : X \to X$ onto $\ker L$ and $Q : Z \to Z$ along
$\mathrm{im}\,L$, a bounded generalized right inverse $K_{P,Q} : Z \to X$ realizing
$K_P \circ (I - Q)$ into $\ker P$, and an orientation isomorphism
$\Lambda : \mathrm{im}\,Q \xrightarrow{\sim} \ker L$. -/
structure MawhinDecomposition (L : X →L[ℝ] Z) where
  /-- Continuous linear projection $P : X \to X$ onto $\ker L$. -/
  projKer : X →L[ℝ] X
  /-- Continuous linear projection $Q : Z \to Z$ onto a closed complement of $\mathrm{im}\,L$. -/
  projCoker : Z →L[ℝ] Z
  /-- Generalized right inverse $K_P \circ (I - Q) : Z \to X$ taking values in $\ker P$. -/
  rightInv : Z →L[ℝ] X
  /-- Orientation isomorphism $\Lambda : \mathrm{im}\,Q \xrightarrow{\sim} \ker L$. -/
  orientationEquiv : projCoker.range ≃L[ℝ] L.ker
  /-- Finite-dimensionality of $\ker L$. -/
  finite_ker : FiniteDimensional ℝ L.ker
  /-- Idempotency $P \circ P = P$. -/
  projKer_idem : projKer.comp projKer = projKer
  /-- Idempotency $Q \circ Q = Q$. -/
  projCoker_idem : projCoker.comp projCoker = projCoker
  /-- The image of $P$ equals $\ker L$. -/
  range_projKer : projKer.range = L.ker
  /-- The kernel of $Q$ equals $\mathrm{im}\,L$. -/
  ker_projCoker : projCoker.ker = L.range
  /-- The generalized right inverse vanishes on $\mathrm{im}\,Q$. -/
  rightInv_comp_projCoker : rightInv.comp projCoker = 0
  /-- The generalized right inverse takes values in $\ker P$. -/
  projKer_comp_rightInv : projKer.comp rightInv = 0
  /-- Right-inverse identity $L(K_{P,Q} z) = z - Q z$ for all $z \in Z$. -/
  apply_rightInv : ∀ z, L (rightInv z) = z - projCoker z
  /-- Left-inverse identity $K_{P,Q}(L x) = x - P x$ for all $x \in X$. -/
  rightInv_apply : ∀ x, rightInv (L x) = x - projKer x

/-- Extensionality for `MawhinDecomposition`: two canonical decompositions agree whenever their
projections, generalized right inverses, and orientation maps on $\mathrm{im}\,Q$ agree. -/
@[ext]
theorem MawhinDecomposition.ext {L : X →L[ℝ] Z} {S₁ S₂ : MawhinDecomposition L}
    (hP : S₁.projKer = S₂.projKer) (hQ : S₁.projCoker = S₂.projCoker)
    (hK : S₁.rightInv = S₂.rightInv)
    (hΛ : ∀ z : Z,
      (S₁.orientationEquiv ⟨S₁.projCoker z, LinearMap.mem_range_self _ _⟩ : X) =
        (S₂.orientationEquiv ⟨S₂.projCoker z, LinearMap.mem_range_self _ _⟩ : X)) :
    S₁ = S₂ := by
  rcases S₁ with ⟨P₁, Q₁, K₁, Λ₁, _, _, _, _, _, _, _, _, _⟩
  rcases S₂ with ⟨P₂, Q₂, K₂, Λ₂, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hP hQ hK hΛ
  subst hP; subst hQ; subst hK
  congr
  ext q
  rcases q with ⟨_, ⟨z, rfl⟩⟩
  exact hΛ z

section DecompositionProperties

variable {L : X →L[ℝ] Z} (S : MawhinDecomposition L)

/-- Pointwise idempotency $P(P x) = P x$. -/
@[simp, grind =]
theorem MawhinDecomposition.projKer_projKer (x : X) : S.projKer (S.projKer x) = S.projKer x :=
  DFunLike.congr_fun S.projKer_idem x

/-- Pointwise idempotency $Q(Q z) = Q z$. -/
@[simp, grind =]
theorem MawhinDecomposition.projCoker_projCoker (z : Z) :
    S.projCoker (S.projCoker z) = S.projCoker z :=
  DFunLike.congr_fun S.projCoker_idem z

/-- Pointwise annihilation $K_{P,Q}(Q z) = 0$. -/
@[simp, grind =]
theorem MawhinDecomposition.rightInv_projCoker (z : Z) : S.rightInv (S.projCoker z) = 0 :=
  DFunLike.congr_fun S.rightInv_comp_projCoker z

/-- Pointwise annihilation $P(K_{P,Q} z) = 0$. -/
@[simp, grind =]
theorem MawhinDecomposition.projKer_rightInv (z : Z) : S.projKer (S.rightInv z) = 0 :=
  DFunLike.congr_fun S.projKer_comp_rightInv z

/-- Every value of $P$ belongs to $\ker L$, so $L(P x) = 0$. -/
@[simp, grind =]
theorem MawhinDecomposition.apply_projKer (x : X) : L (S.projKer x) = 0 :=
  LinearMap.mem_ker.mp (S.range_projKer ▸ LinearMap.mem_range_self S.projKer.toLinearMap x)

/-- Every value of $L$ belongs to $\ker Q$, so $Q(L x) = 0$. -/
@[simp, grind =]
theorem MawhinDecomposition.projCoker_apply (x : X) : S.projCoker (L x) = 0 :=
  LinearMap.mem_ker.mp (S.ker_projCoker.symm ▸ LinearMap.mem_range_self L.toLinearMap x)

/-- For every $x \in \ker L$, $P x = x$. -/
theorem MawhinDecomposition.projKer_eq_self_of_mem_ker {x : X} (hx : x ∈ L.ker) :
    S.projKer x = x := by
  rw [← S.range_projKer] at hx
  rcases LinearMap.mem_range.mp hx with ⟨y, rfl⟩
  exact S.projKer_projKer y

/-- Finite-dimensionality of $\mathrm{im}\,Q$ transferred from $\ker L$ via $\Lambda^{-1}$. -/
theorem MawhinDecomposition.finiteDimensional_range_projCoker :
    FiniteDimensional ℝ S.projCoker.range := by
  have := S.finite_ker
  exact S.orientationEquiv.symm.toLinearEquiv.finiteDimensional

/-- Topological direct-sum complement $X = \ker L \oplus \ker P$. -/
theorem isTopCompl_ker_ker_projKer : Submodule.IsTopCompl L.ker S.projKer.ker :=
  S.range_projKer ▸ ContinuousLinearMap.IsIdempotentElem.isTopCompl S.projKer_idem

/-- Direct-sum decomposition $X = \ker L \oplus \ker P$. -/
theorem isCompl_ker_ker_projKer : IsCompl L.ker S.projKer.ker :=
  (isTopCompl_ker_ker_projKer S).isCompl

/-- Topological direct-sum complement $Z = \mathrm{im}\,L \oplus \mathrm{im}\,Q$. -/
theorem isTopCompl_range_range_projCoker : Submodule.IsTopCompl L.range S.projCoker.range :=
  S.ker_projCoker ▸ (ContinuousLinearMap.IsIdempotentElem.isTopCompl S.projCoker_idem).symm

/-- Direct-sum decomposition $Z = \mathrm{im}\,L \oplus \mathrm{im}\,Q$. -/
theorem isCompl_range_range_projCoker : IsCompl L.range S.projCoker.range :=
  (isTopCompl_range_range_projCoker S).isCompl

/-- Restricted bounded right-inverse isomorphism $K_P : \mathrm{im}\,L \xrightarrow{\sim} \ker P$
inverse to $L|_{\ker P}$. -/
def restrictedRightInv : L.range ≃L[ℝ] S.projKer.ker :=
  ContinuousLinearEquiv.equivOfInverse
    ((S.rightInv.domRestrict L.range).codRestrict S.projKer.ker
      fun z ↦ by exact LinearMap.mem_ker.mpr (S.projKer_rightInv z.1))
    ((L.domRestrict S.projKer.ker).codRestrict L.range
      fun x ↦ by exact LinearMap.mem_range_self L.toLinearMap x.1)
    (fun z ↦ by
      ext
      have hz0 : S.projCoker z.1 = 0 := LinearMap.mem_ker.mp (S.ker_projCoker.symm ▸ z.2)
      change L (S.rightInv z.1) = z.1; rw [S.apply_rightInv, hz0, sub_zero])
    (fun x ↦ by
      ext
      have hx0 : S.projKer x.1 = 0 := LinearMap.mem_ker.mp x.2
      change S.rightInv (L x.1) = x.1; rw [S.rightInv_apply, hx0, sub_zero])

/-- Definitional unfolding of `restrictedRightInv`. -/
theorem restrictedRightInv_def :
    restrictedRightInv S =
      ContinuousLinearEquiv.equivOfInverse
        ((S.rightInv.domRestrict L.range).codRestrict S.projKer.ker
          fun z ↦ LinearMap.mem_ker.mpr (S.projKer_rightInv z.1))
        ((L.domRestrict S.projKer.ker).codRestrict L.range
          fun x ↦ LinearMap.mem_range_self L.toLinearMap x.1)
        (fun z ↦ Subtype.ext (by
          have hz0 : S.projCoker z.1 = 0 := LinearMap.mem_ker.mp (S.ker_projCoker.symm ▸ z.2)
          change L (S.rightInv z.1) = z.1; rw [S.apply_rightInv, hz0, sub_zero]))
        (fun x ↦ Subtype.ext (by
          have hx0 : S.projKer x.1 = 0 := LinearMap.mem_ker.mp x.2
          change S.rightInv (L x.1) = x.1; rw [S.rightInv_apply, hx0, sub_zero])) := rfl

/-- Coercion of `restrictedRightInv S z` to $X$ agrees with `S.rightInv z.1`. -/
@[simp, grind =]
theorem coe_restrictedRightInv_apply (z : L.range) :
    (restrictedRightInv S z : X) = S.rightInv z.1 := rfl

/-- Coercion of `(restrictedRightInv S).symm x` to $Z$ agrees with $L x$. -/
@[simp, grind =]
theorem coe_restrictedRightInv_symm_apply (x : S.projKer.ker) :
    ((restrictedRightInv S).symm x : Z) = L x.1 := rfl

/-- Right-inverse property $L(K_P z) = z$ on $\mathrm{im}\,L$. -/
theorem apply_restrictedRightInv (z : L.range) : L (restrictedRightInv S z : X) = z.1 := by
  have hz0 : S.projCoker z.1 = 0 := LinearMap.mem_ker.mp (S.ker_projCoker.symm ▸ z.2)
  rw [coe_restrictedRightInv_apply, S.apply_rightInv, hz0, sub_zero]

/-- For every $z \in Z$, $z - Q z \in \mathrm{im}\,L$. -/
theorem sub_projCoker_mem_range (z : Z) : z - S.projCoker z ∈ L.range := by
  rw [← S.ker_projCoker, LinearMap.mem_ker]
  change S.projCoker (z - S.projCoker z) = 0
  rw [map_sub, S.projCoker_projCoker, sub_self]

/-- Factorization $K_{P,Q} z = K_P(z - Q z)$ expressing `rightInv` as $K_P \circ (I - Q)$. -/
theorem rightInv_eq_restrictedRightInv_sub_projCoker (z : Z) :
    S.rightInv z = (restrictedRightInv S ⟨z - S.projCoker z, sub_projCoker_mem_range S z⟩ : X) := by
  simp [coe_restrictedRightInv_apply, map_sub, S.rightInv_projCoker]

/-- Invariance $K_{P,Q}(z - Q z) = K_{P,Q} z$ under subtracting the cokernel projection. -/
@[simp, grind =]
theorem rightInv_sub_projCoker (z : Z) : S.rightInv (z - S.projCoker z) = S.rightInv z := by
  rw [map_sub, S.rightInv_projCoker, sub_zero]

/-- Any operator admitting a `MawhinDecomposition` is Fredholm of index $0$. -/
theorem MawhinDecomposition.isFredholm_and_index_eq_zero (S : MawhinDecomposition L) :
    L.IsFredholm ∧ L.index = 0 := by
  have hfinQ : FiniteDimensional ℝ S.projCoker.range := S.finiteDimensional_range_projCoker
  have hfinKer : FiniteDimensional ℝ L.ker := S.finite_ker
  have hcoker_equiv : (Z ⧸ L.range) ≃ₗ[ℝ] S.projCoker.range :=
    Submodule.quotientEquivOfIsCompl _ _ (isCompl_range_range_projCoker S)
  have pkg : L.FredholmPackage :=
    { decDom := ⟨L.ker, S.projKer.ker, (isTopCompl_ker_ker_projKer S).symm, hfinKer⟩
      decCodom := ⟨S.projCoker.range, L.range, isTopCompl_range_range_projCoker S, hfinQ⟩
      equiv := (restrictedRightInv S).symm
      eq_equiv := by
        ext x
        have hP : S.projKer = L.ker.projectionL S.projKer.ker (isTopCompl_ker_ker_projKer S) := by
          simpa [S.range_projKer] using
            ContinuousLinearMap.IsIdempotentElem.eq_projectionL S.projKer_idem
        have hproj : (S.projKer.ker.projectionOntoL L.ker
            (isTopCompl_ker_ker_projKer S).symm x : X) = x - S.projKer x := by
          rw [Submodule.coe_projectionOntoL_apply,
            Submodule.projectionL_eq_self_sub_projectionL (isTopCompl_ker_ker_projKer S), ← hP]
        simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
          ContinuousLinearEquiv.coe_coe, coe_restrictedRightInv_symm_apply]
        change L x =
          L (S.projKer.ker.projectionOntoL L.ker (isTopCompl_ker_ker_projKer S).symm x : X)
        rw [hproj, map_sub, S.apply_projKer, sub_zero] }
  refine ⟨pkg.isFredholm, ?_⟩
  rw [ContinuousLinearMap.index_eq_finrank_sub, hcoker_equiv.finrank_eq,
    S.orientationEquiv.toLinearEquiv.finrank_eq, sub_self]

end DecompositionProperties

/-- Every index-zero Fredholm operator $L : X \to Z$ between real normed spaces (in particular,
between Banach spaces) admits a `MawhinDecomposition`. -/
theorem exists_mawhinDecomposition {L : X →L[ℝ] Z} (hF : L.IsFredholm) (hind : L.index = 0) :
    Nonempty (MawhinDecomposition L) := by
  obtain ⟨pkg⟩ := hF.nonempty_fredholmPackage
  let P : X →L[ℝ] X := pkg.decDom.X₀.projectionL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let Q : Z →L[ℝ] Z := pkg.decCodom.X₀.projectionL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm
  let K : Z →L[ℝ] X := pkg.quasiInverse
  have hrangeP : P.range = L.ker :=
    (Submodule.range_projectionL pkg.decDom.isTopCompl.symm).trans pkg.ker_eq.symm
  have hkerQ : Q.ker = L.range :=
    (Submodule.ker_projectionL pkg.decCodom.isTopCompl.symm).trans pkg.range_eq.symm
  have hrangeQ : Q.range = pkg.decCodom.X₀ :=
    Submodule.range_projectionL pkg.decCodom.isTopCompl.symm
  have hfinKer : FiniteDimensional ℝ L.ker := hF.finite_ker
  have hfinRangeQ : FiniteDimensional ℝ Q.range := by rw [hrangeQ]; exact pkg.decCodom.finite_X₀
  have hcomplQ : IsCompl L.range Q.range := by
    rw [pkg.range_eq, hrangeQ]; exact pkg.decCodom.isTopCompl.isCompl
  have hfr_eq : Module.finrank ℝ Q.range = Module.finrank ℝ L.ker := by
    have hq := (Submodule.quotientEquivOfIsCompl _ _ hcomplQ).finrank_eq
    have hi := L.index_eq_finrank_sub
    omega
  refine ⟨{
    projKer := P, projCoker := Q, rightInv := K
    orientationEquiv := ContinuousLinearEquiv.ofFinrankEq hfr_eq
    finite_ker := hfinKer
    projKer_idem := Submodule.isIdempotentElem_projectionL _
    projCoker_idem := Submodule.isIdempotentElem_projectionL _
    range_projKer := hrangeP, ker_projCoker := hkerQ
    rightInv_comp_projCoker := by
      ext z
      have hz : Q z ∈ pkg.decCodom.X₀ := Submodule.projectionL_apply_mem _ z
      simp [K, ContinuousLinearMap.FredholmPackage.quasiInverse,
        Submodule.projectionOntoL_apply_eq_zero_of_mem_right pkg.decCodom.isTopCompl hz]
    projKer_comp_rightInv := by
      ext z
      have hKz : K z ∈ pkg.decDom.X₁ := by
        simp [K, ContinuousLinearMap.FredholmPackage.quasiInverse]
      exact Submodule.projectionL_apply_eq_zero_of_mem_right pkg.decDom.isTopCompl.symm hKz
    apply_rightInv := fun z ↦ by
      have hsub : (pkg.decCodom.proj z : Z) = z - Q z := by
        simpa [Q] using Submodule.projectionL_eq_self_sub_projectionL pkg.decCodom.isTopCompl.symm z
      conv_lhs => rw [pkg.eq_equiv]
      simp only [K, ContinuousLinearMap.FredholmPackage.quasiInverse,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        Submodule.projectionOntoL_apply_left, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hsub
    rightInv_apply := fun x ↦ by
      have hsub : (pkg.decDom.proj x : X) = x - P x := by
        simpa [P] using Submodule.projectionL_eq_self_sub_projectionL pkg.decDom.isTopCompl.symm x
      conv_lhs => rw [pkg.eq_equiv]
      simp only [K, ContinuousLinearMap.FredholmPackage.quasiInverse,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        Submodule.projectionOntoL_apply_left, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      exact hsub }⟩

/-- Between Banach spaces $X$ and $Z$, finite-dimensionality of $\ker L$ and $Z / \mathrm{im}\,L$
with $\mathrm{ind}(L) = 0$ suffices to construct a `MawhinDecomposition`. -/
theorem exists_mawhinDecomposition_of_finite_ker_coker [CompleteSpace X] [CompleteSpace Z]
    {L : X →L[ℝ] Z} (hker : FiniteDimensional ℝ L.ker)
    (hcoker : FiniteDimensional ℝ (Z ⧸ L.range)) (hind : L.index = 0) :
    Nonempty (MawhinDecomposition L) :=
  exists_mawhinDecomposition (.of_finite_ker_coker L hker hcoker) hind

/-- Canonical `MawhinDecomposition` for a continuous linear isomorphism $e : X \xrightarrow{\sim}
Z$, with $P = 0$, $Q = 0$, and $K_{P,Q} = e^{-1}$. -/
def MawhinDecomposition.ofEquiv (e : X ≃L[ℝ] Z) : MawhinDecomposition (e : X →L[ℝ] Z) where
  projKer := 0
  projCoker := 0
  rightInv := (e.symm : Z →L[ℝ] X)
  orientationEquiv :=
    ContinuousLinearEquiv.equivOfInverse
      (0 : (0 : Z →L[ℝ] Z).range →L[ℝ] (e : X →L[ℝ] Z).ker)
      (0 : (e : X →L[ℝ] Z).ker →L[ℝ] (0 : Z →L[ℝ] Z).range)
      (fun z ↦ by ext; have hz : z.1 = 0 := (by simpa using z.2); exact hz.symm)
      (fun x ↦ by ext; exact (e.map_eq_zero_iff.mp x.2).symm)
  finite_ker := by
    have hbot : (e : X →L[ℝ] Z).ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
    rw [hbot]; infer_instance
  projKer_idem := by simp
  projCoker_idem := by simp
  range_projKer := by
    have hbot : (e : X →L[ℝ] Z).ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
    rw [hbot]; exact LinearMap.range_zero
  ker_projCoker := by
    have htop : (e : X →L[ℝ] Z).range = ⊤ := LinearMap.range_eq_top.mpr e.surjective
    rw [htop]; exact LinearMap.ker_zero
  rightInv_comp_projCoker := by simp
  projKer_comp_rightInv := by simp
  apply_rightInv := fun z ↦ by simp
  rightInv_apply := fun x ↦ by simp

/-- Kernel projection of `MawhinDecomposition.ofEquiv e` is $0$. -/
@[simp, grind =]
theorem MawhinDecomposition.ofEquiv_projKer (e : X ≃L[ℝ] Z) :
    (MawhinDecomposition.ofEquiv e).projKer = 0 := rfl

/-- Cokernel projection of `MawhinDecomposition.ofEquiv e` is $0$. -/
@[simp, grind =]
theorem MawhinDecomposition.ofEquiv_projCoker (e : X ≃L[ℝ] Z) :
    (MawhinDecomposition.ofEquiv e).projCoker = 0 := rfl

/-- Generalized right inverse of `MawhinDecomposition.ofEquiv e` is $e^{-1}$. -/
@[simp, grind =]
theorem MawhinDecomposition.ofEquiv_rightInv (e : X ≃L[ℝ] Z) :
    (MawhinDecomposition.ofEquiv e).rightInv = (e.symm : Z →L[ℝ] X) := rfl

/-- Every continuous linear equivalence $e : X \xrightarrow{\sim} Z$ is Fredholm of index $0$. -/
theorem isFredholm_and_index_eq_zero_of_equiv (e : X ≃L[ℝ] Z) :
    (e : X →L[ℝ] Z).IsFredholm ∧ (e : X →L[ℝ] Z).index = 0 :=
  ⟨e.isFredholm, e.index_eq_zero⟩

/-- Compatibility criterion: $L u = z$ is solvable if and only if $Q z = 0$. -/
theorem solvable_iff_projCoker_eq_zero {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (z : Z) :
    (∃ u, L u = z) ↔ S.projCoker z = 0 := by
  change z ∈ L.range ↔ S.projCoker z = 0; rw [← S.ker_projCoker]; rfl

/-- Lyapunov–Schmidt operational equivalence: $L u = N(u)$ holds if and only if $Q N(u) = 0$ and
$u - K_{P,Q} N(u) \in \ker L$. -/
theorem coincidence_iff_coupled_system {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z)
    (u : X) : L u = N u ↔ S.projCoker (N u) = 0 ∧ u - S.rightInv (N u) ∈ L.ker := by
  refine ⟨fun h ↦ ⟨h ▸ S.projCoker_apply u, ?_⟩, fun ⟨hQ, hker⟩ ↦ ?_⟩
  · rw [← h, S.rightInv_apply, sub_sub_cancel, ← S.range_projKer]
    exact LinearMap.mem_range_self S.projKer.toLinearMap u
  · have hsub : L (u - S.rightInv (N u)) = 0 := LinearMap.mem_ker.mp hker
    rw [map_sub, sub_eq_zero] at hsub
    rw [hsub, S.apply_rightInv, hQ, sub_zero]

/-- Explicit $(I - Q)$-form of the coupled system for $L u = N(u)$. -/
theorem coincidence_iff_coupled_system_sub_projCoker {L : X →L[ℝ] Z} (S : MawhinDecomposition L)
    (N : X → Z) (u : X) :
    L u = N u ↔ S.projCoker (N u) = 0 ∧ u - S.rightInv (N u - S.projCoker (N u)) ∈ L.ker := by
  rw [rightInv_sub_projCoker, coincidence_iff_coupled_system]

/-- Gaines–Mawhin auxiliary fixed-point operator
$\Phi_{S,N}(u) = P u + \Lambda Q N(u) + K_P(I - Q) N(u)$ on $X$. -/
def mawhinAuxMap {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) (u : X) : X :=
  S.projKer u + (S.orientationEquiv ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩ : X) +
    S.rightInv (N u)

/-- Definitional unfolding of `mawhinAuxMap`. -/
theorem mawhinAuxMap_def {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) :
    mawhinAuxMap S N = fun u ↦ S.projKer u +
      (S.orientationEquiv ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩ : X) +
      S.rightInv (N u) := rfl

/-- Fixed-point equivalence $\Phi_{S,N}(u) = u \iff L u = N(u)$ for `mawhinAuxMap`. -/
@[simp]
theorem mawhinAuxMap_fixed_iff {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) (u : X) :
    mawhinAuxMap S N u = u ↔ L u = N u := by
  constructor
  · intro hfix
    let q : S.projCoker.range := ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩
    let w : L.ker := S.orientationEquiv q
    have hP : S.projKer (mawhinAuxMap S N u) = S.projKer u := congrArg S.projKer hfix
    have hw0_coe : w.1 = 0 := by
      change S.projKer (S.projKer u + w.1 + S.rightInv (N u)) = S.projKer u at hP
      rw [map_add, map_add, S.projKer_projKer, S.projKer_eq_self_of_mem_ker w.2,
        S.projKer_rightInv, add_zero, add_eq_left] at hP
      exact hP
    have hQ0 : S.projCoker (N u) = 0 :=
      congrArg Subtype.val (S.orientationEquiv.injective
        ((Subtype.ext hw0_coe : w = 0).trans (map_zero _).symm))
    have hu_eq : u = S.projKer u + S.rightInv (N u) := by
      have hfix' : S.projKer u + w.1 + S.rightInv (N u) = u := hfix
      rw [hw0_coe, add_zero] at hfix'; exact hfix'.symm
    conv_lhs => rw [hu_eq]
    rw [map_add, S.apply_projKer, zero_add, S.apply_rightInv, hQ0, sub_zero]
  · intro hLu
    have hq0 : (⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩ : S.projCoker.range) = 0 :=
      Subtype.ext (hLu ▸ S.projCoker_apply u)
    have hK : S.rightInv (N u) = u - S.projKer u := hLu ▸ S.rightInv_apply u
    simp [mawhinAuxMap, hq0, hK]

/-- For an isomorphism $e : X \xrightarrow{\sim} Z$, `mawhinAuxMap` simplifies to $e^{-1} \circ N$.
-/
@[simp]
theorem mawhinAuxMap_ofEquiv (e : X ≃L[ℝ] Z) (N : X → Z) (u : X) :
    mawhinAuxMap (MawhinDecomposition.ofEquiv e) N u = e.symm (N u) := by
  have hq0 : (⟨(MawhinDecomposition.ofEquiv e).projCoker (N u),
      LinearMap.mem_range_self _ _⟩ :
      (MawhinDecomposition.ofEquiv e).projCoker.range) = 0 := Subtype.ext (by simp)
  rw [mawhinAuxMap, hq0, map_zero]; simp

/-- Function-level form of `mawhinAuxMap_ofEquiv`. -/
theorem mawhinAuxMap_ofEquiv_eq (e : X ≃L[ℝ] Z) (N : X → Z) :
    mawhinAuxMap (MawhinDecomposition.ofEquiv e) N = e.symm ∘ N :=
  funext (mawhinAuxMap_ofEquiv e N)

end CanonicalDecomposition

section LCompactness

private lemma isCompact_closure_image_add {α E : Type*} [NormedAddCommGroup E] {A : Set α}
    {g₁ g₂ : α → E} (h₁ : IsCompact (closure (g₁ '' A))) (h₂ : IsCompact (closure (g₂ '' A))) :
    IsCompact (closure ((fun a ↦ g₁ a + g₂ a) '' A)) := by
  have hsum : IsCompact ((fun p : E × E ↦ p.1 + p.2) '' (closure (g₁ '' A) ×ˢ closure (g₂ '' A))) :=
    (h₁.prod h₂).image continuous_add
  refine hsum.of_isClosed_subset isClosed_closure (closure_minimal ?_ hsum.isClosed)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨(g₁ a, g₂ a), ⟨subset_closure ⟨a, ha, rfl⟩, subset_closure ⟨a, ha, rfl⟩⟩, rfl⟩

private lemma isCompact_homotopy_fixed_of_no_frontier {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E → E} {O : Set E} (hO_open : IsOpen O)
    (hG_cont : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure O))
    (hGK : IsCompact (closure ((fun p : ℝ × E ↦ G p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O))))
    (hfr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier O, G t u ≠ u) :
    Dynamics.IsCompactAdmissibleHomotopyOn G O := by
  rw [Dynamics.isCompactAdmissibleHomotopyOn_iff]
  let cyl : Set (ℝ × E) := Set.Icc (0 : ℝ) 1 ×ˢ closure O
  refine ⟨hO_open, hG_cont.mono (Set.prod_mono Set.Subset.rfl subset_closure),
    hGK.of_isClosed_subset isClosed_closure
      (closure_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl subset_closure))), ?_⟩
  let Zset : Set (ℝ × E) := cyl ∩ (fun p : ℝ × E ↦ G p.1 p.2 - p.2) ⁻¹' {(0 : E)}
  have hZ_closed : IsClosed Zset :=
    (hG_cont.sub continuousOn_snd).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_closure) isClosed_singleton
  have hZ_comp : IsCompact Zset :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hGK).of_isClosed_subset hZ_closed
      fun ⟨_, u⟩ ⟨⟨ht, hu_cl⟩, h0⟩ ↦
        ⟨ht, subset_closure ⟨(_, u), ⟨ht, hu_cl⟩, sub_eq_zero.mp h0⟩⟩
  have hfix_eq : {u ∈ O | ∃ t ∈ Set.Icc (0 : ℝ) 1, G t u = u} = Prod.snd '' Zset := by
    ext u
    refine ⟨fun ⟨huO, t, ht, htu⟩ ↦ ⟨(t, u), ⟨⟨ht, subset_closure huO⟩, by simp [htu]⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, v⟩, ⟨⟨ht, hv_cl⟩, h0⟩, rfl⟩
    have hfix : G t v = v := sub_eq_zero.mp h0
    refine ⟨?_, t, ht, hfix⟩
    by_contra hvO
    exact hfr t ht v ⟨hv_cl, by rwa [hO_open.interior_eq]⟩ hfix
  exact hfix_eq ▸ hZ_comp.image continuous_snd

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma isCompact_closure_smul_cyl {O : Set X} {g : X → X}
    (hg : IsCompact (closure (g '' closure O))) :
    IsCompact (closure ((fun p : ℝ × X ↦ p.1 • g p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O))) := by
  have hprod : IsCompact
      ((fun q : ℝ × X ↦ q.1 • q.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (g '' closure O))) :=
    (isCompact_Icc.prod hg).image continuous_smul
  refine hprod.of_isClosed_subset isClosed_closure (closure_minimal ?_ hprod.isClosed)
  rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
  exact ⟨(t, g u), ⟨ht, subset_closure ⟨u, hu, rfl⟩⟩, rfl⟩

/-- $L$-compactness of $N : X \to Z$ on $\overline{\mathcal{O}}$ with respect to canonical
decomposition $S$: continuity on $\overline{\mathcal{O}}$, boundedness of
$Q N(\overline{\mathcal{O}})$, and compact closure of $K_P(I - Q) N(\overline{\mathcal{O}})$. -/
def IsLCompactOn {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) (O : Set X) : Prop :=
  ContinuousOn N (closure O) ∧
    Bornology.IsBounded ((fun u ↦ S.projCoker (N u)) '' closure O) ∧
    IsCompact (closure ((fun u ↦ S.rightInv (N u)) '' closure O))

/-- Definitional equality for `IsLCompactOn`. -/
theorem isLCompactOn_def {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) (O : Set X) :
    IsLCompactOn S N O = (ContinuousOn N (closure O) ∧
      Bornology.IsBounded ((fun u ↦ S.projCoker (N u)) '' closure O) ∧
      IsCompact (closure ((fun u ↦ S.rightInv (N u)) '' closure O))) := rfl

/-- Equivalence characterization of `IsLCompactOn`. -/
@[simp, grind =]
theorem isLCompactOn_iff {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) (O : Set X) :
    IsLCompactOn S N O ↔ ContinuousOn N (closure O) ∧
      Bornology.IsBounded ((fun u ↦ S.projCoker (N u)) '' closure O) ∧
      IsCompact (closure ((fun u ↦ S.rightInv (N u)) '' closure O)) := Iff.rfl

/-- For an isomorphism $e : X \xrightarrow{\sim} Z$, $L$-compactness reduces to continuity of $N$
on $\overline{\mathcal{O}}$ and compact closure of $(e^{-1} \circ N)(\overline{\mathcal{O}})$. -/
theorem isLCompactOn_ofEquiv_iff (e : X ≃L[ℝ] Z) (N : X → Z) (O : Set X) :
    IsLCompactOn (MawhinDecomposition.ofEquiv e) N O ↔
      ContinuousOn N (closure O) ∧ IsCompact (closure ((fun u ↦ e.symm (N u)) '' closure O)) := by
  rw [isLCompactOn_iff]
  have hbdd : Bornology.IsBounded
      ((fun u ↦ (MawhinDecomposition.ofEquiv e).projCoker (N u)) '' closure O) :=
    (Bornology.isBounded_singleton (x := (0 : Z))).subset (by rintro _ ⟨_, _, rfl⟩; simp)
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hbdd, h.2⟩⟩

/-- Constant maps $u \mapsto z_0$ are $L$-compact on every domain $\mathcal{O}$. -/
theorem isLCompactOn_const {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (z₀ : Z) (O : Set X) :
    IsLCompactOn S (fun _ ↦ z₀) O :=
  ⟨continuousOn_const,
    (Bornology.isBounded_singleton (x := S.projCoker z₀)).subset (by rintro _ ⟨_, _, rfl⟩; rfl),
    isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨_, _, rfl⟩; rfl) isClosed_singleton)⟩

private lemma isCompact_closure_image_of_bounded_mem_submodule {α : Type*} (V : Submodule ℝ X)
    [FiniteDimensional ℝ V] {A : Set α} {g : α → X} (hmem : ∀ a ∈ A, g a ∈ V)
    (hbdd : Bornology.IsBounded (g '' A)) : IsCompact (closure (g '' A)) := by
  classical
  let gV : α → V := fun a ↦ if h : g a ∈ V then ⟨g a, h⟩ else 0
  have hgV_coe : ∀ a ∈ A, (gV a : X) = g a := fun a ha ↦ by simp [gV, hmem a ha]
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hbdd
  have hbddV : Bornology.IsBounded (gV '' A) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V)]
    refine ⟨C, ?_⟩; rintro _ ⟨a, ha, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, hgV_coe a ha] using hC ⟨a, ha, rfl⟩
  have hKX : IsCompact ((Subtype.val : V → X) '' closure (gV '' A)) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbddV.closure).image
      continuous_subtype_val
  refine hKX.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKX.isClosed)
  rintro _ ⟨a, ha, rfl⟩; exact ⟨gV a, subset_closure ⟨a, ha, rfl⟩, hgV_coe a ha⟩

private lemma isCompact_closure_orientation_image {α : Type*} {L : X →L[ℝ] Z}
    (S : MawhinDecomposition L) {A : Set α} {F : α → Z}
    (hbdd : Bornology.IsBounded ((fun a ↦ S.projCoker (F a)) '' A)) :
    IsCompact (closure ((fun a ↦
      (S.orientationEquiv ⟨S.projCoker (F a), LinearMap.mem_range_self _ _⟩ : X)) '' A)) := by
  have : FiniteDimensional ℝ L.ker := S.finite_ker
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Z)).mp hbdd
  refine isCompact_closure_image_of_bounded_mem_submodule L.ker
    (fun a _ ↦ (S.orientationEquiv ⟨S.projCoker (F a), LinearMap.mem_range_self _ _⟩).2) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
  refine ⟨‖S.orientationEquiv.toContinuousLinearMap‖ * max C 0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]
  let q : S.projCoker.range := ⟨S.projCoker (F a), LinearMap.mem_range_self _ _⟩
  have hq_le : ‖q‖ ≤ max C 0 := by
    have hQa_le : ‖S.projCoker (F a)‖ ≤ C := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨a, ha, rfl⟩
    exact hQa_le.trans (le_max_left C 0)
  exact (S.orientationEquiv.toContinuousLinearMap.le_opNorm q).trans
    (mul_le_mul_of_nonneg_left hq_le (norm_nonneg _))

private lemma continuousOn_mawhinAuxMap_param {α : Type*} [TopologicalSpace α] {L : X →L[ℝ] Z}
    (S : MawhinDecomposition L) {A : Set α} {uMap : α → X} {F : α → Z}
    (hu : ContinuousOn uMap A) (hF : ContinuousOn F A) :
    ContinuousOn (fun a ↦ S.projKer (uMap a) +
      (S.orientationEquiv ⟨S.projCoker (F a), LinearMap.mem_range_self _ _⟩ : X) +
      S.rightInv (F a)) A :=
  ((S.projKer.continuous.comp_continuousOn hu).add
    ((continuous_subtype_val.comp (S.orientationEquiv.continuous.comp
      S.projCoker.rangeRestrict.continuous)).comp_continuousOn hF)).add
    (S.rightInv.continuous.comp_continuousOn hF)

/-- $L$-compactness of a one-parameter homotopy $H : \mathbb{R} \to X \to Z$ on
$[0, 1] \times \overline{\mathcal{O}}$ with respect to $S$. -/
def IsLCompactHomotopyOn {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (H : ℝ → X → Z)
    (O : Set X) : Prop :=
  ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure O) ∧
    Bornology.IsBounded
      ((fun p : ℝ × X ↦ S.projCoker (H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O)) ∧
    IsCompact (closure
      ((fun p : ℝ × X ↦ S.rightInv (H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O)))

/-- Definitional equality for `IsLCompactHomotopyOn`. -/
theorem isLCompactHomotopyOn_def {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (H : ℝ → X → Z)
    (O : Set X) : IsLCompactHomotopyOn S H O =
      (ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure O) ∧
        Bornology.IsBounded
          ((fun p : ℝ × X ↦ S.projCoker (H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O)) ∧
        IsCompact (closure
          ((fun p : ℝ × X ↦ S.rightInv (H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O)))) := rfl

/-- Equivalence characterization of `IsLCompactHomotopyOn`. -/
@[simp, grind =]
theorem isLCompactHomotopyOn_iff {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (H : ℝ → X → Z)
    (O : Set X) : IsLCompactHomotopyOn S H O ↔
      ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure O) ∧
        Bornology.IsBounded
          ((fun p : ℝ × X ↦ S.projCoker (H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O)) ∧
        IsCompact (closure
          ((fun p : ℝ × X ↦ S.rightInv (H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure O))) :=
  Iff.rfl

/-- Every $L$-compact homotopy without boundary solutions induces a Leray–Schauder
compact-admissible homotopy of `mawhinAuxMap`. -/
theorem isCompactAdmissibleHomotopyOn_mawhinAuxMap {L : X →L[ℝ] Z} {S : MawhinDecomposition L}
    {H : ℝ → X → Z} {O : Set X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hH : IsLCompactHomotopyOn S H O)
    (hfr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier O, L u ≠ H t u) :
    Dynamics.IsCompactAdmissibleHomotopyOn (fun t ↦ mawhinAuxMap S (H t)) O := by
  have : FiniteDimensional ℝ L.ker := S.finite_ker
  let cyl : Set (ℝ × X) := Set.Icc (0 : ℝ) 1 ×ˢ closure O
  have hK1 : IsCompact (closure ((fun p : ℝ × X ↦ S.projKer p.2) '' cyl)) :=
    isCompact_closure_image_of_bounded_mem_submodule L.ker
      (fun p _ ↦ S.range_projKer ▸ LinearMap.mem_range_self S.projKer.toLinearMap p.2)
      ((S.projKer.lipschitzWith.isBounded_image hO_bdd.closure).subset
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp.2, rfl⟩))
  exact isCompact_homotopy_fixed_of_no_frontier hO_open
    (continuousOn_mawhinAuxMap_param S continuousOn_snd hH.1)
    (isCompact_closure_image_add
      (isCompact_closure_image_add hK1 (isCompact_closure_orientation_image S hH.2.1)) hH.2.2)
    fun t ht u hu hfix ↦ hfr t ht u hu ((mawhinAuxMap_fixed_iff S (H t) u).mp hfix)

/-- If $\mathcal{O} \subseteq X$ is bounded and open, $N$ is $L$-compact on
$\overline{\mathcal{O}}$, and $L u \ne N(u)$ for all $u \in \partial \mathcal{O}$, then
`mawhinAuxMap S N` is Leray–Schauder compact-admissible on $\mathcal{O}$. -/
theorem isCompactAdmissibleOn_mawhinAuxMap {L : X →L[ℝ] Z} {S : MawhinDecomposition L}
    {N : X → Z} {O : Set X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hN : IsLCompactOn S N O) (hfr : ∀ u ∈ frontier O, L u ≠ N u) :
    Dynamics.IsCompactAdmissibleOn (mawhinAuxMap S N) O := by
  have hconstH : IsLCompactHomotopyOn S (fun _ ↦ N) O :=
    ⟨hN.1.comp continuousOn_snd fun _ hp ↦ hp.2,
      hN.2.1.subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp.2, rfl⟩),
      hN.2.2.of_isClosed_subset isClosed_closure
        (closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp.2, rfl⟩))⟩
  exact (isCompactAdmissibleHomotopyOn_mawhinAuxMap hO_open hO_bdd hconstH
    fun _ _ ↦ hfr).at_mem (t := 0) ⟨le_rfl, zero_le_one⟩

/-- Any affine homotopy $H_\lambda(u) = (1 - \lambda) z_0 + \lambda N(u)$ from a constant vector
$z_0 \in Z$ to an $L$-compact operator $N$ is $L$-compact on $\mathcal{O}$. -/
theorem IsLCompactOn.affineHomotopy {L : X →L[ℝ] Z} {S : MawhinDecomposition L} {N : X → Z}
    {O : Set X} (hN : IsLCompactOn S N O) (z₀ : Z) :
    IsLCompactHomotopyOn S (fun t u ↦ (1 - t) • z₀ + t • N u) O := by
  let cyl : Set (ℝ × X) := Set.Icc (0 : ℝ) 1 ×ˢ closure O
  refine ⟨(((continuous_const.sub continuous_fst).smul continuous_const).continuousOn).add
    (continuousOn_fst.smul (hN.1.comp continuousOn_snd fun _ hp ↦ hp.2)), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Z)).mp hN.2.1
    rw [Metric.isBounded_iff_subset_closedBall (0 : Z)]
    refine ⟨‖S.projCoker z₀‖ + max C 0, ?_⟩
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, map_add, map_smul]
    have hQu_le : ‖S.projCoker (N u)‖ ≤ max C 0 := by
      have h1 : ‖S.projCoker (N u)‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨u, hu, rfl⟩
      exact h1.trans (le_max_left C 0)
    have h1mt : ‖1 - t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
    have ht1 : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
    calc
      ‖(1 - t) • S.projCoker z₀ + t • S.projCoker (N u)‖
        ≤ ‖1 - t‖ * ‖S.projCoker z₀‖ + ‖t‖ * ‖S.projCoker (N u)‖ := by
          simpa [norm_smul] using norm_add_le ((1 - t) • S.projCoker z₀) (t • S.projCoker (N u))
      _ ≤ 1 * ‖S.projCoker z₀‖ + 1 * max C 0 :=
        add_le_add (mul_le_mul_of_nonneg_right h1mt (norm_nonneg _))
          (mul_le_mul ht1 hQu_le (norm_nonneg _) zero_le_one)
      _ = ‖S.projCoker z₀‖ + max C 0 := by ring
  · have heq : ((fun p : ℝ × X ↦ S.rightInv ((1 - p.1) • z₀ + p.1 • N p.2)) '' cyl) =
        ((fun p : ℝ × X ↦ (1 - p.1) • S.rightInv z₀ + p.1 • S.rightInv (N p.2)) '' cyl) :=
      Set.image_congr fun p _ ↦ by simp [map_add, map_smul]
    rw [heq]
    have hseg : IsCompact ((fun t : ℝ ↦ (1 - t) • S.rightInv z₀) '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const)
    have hK_left : IsCompact (closure ((fun p : ℝ × X ↦ (1 - p.1) • S.rightInv z₀) '' cyl)) :=
      hseg.of_isClosed_subset isClosed_closure
        (closure_minimal (by rintro _ ⟨⟨t, _⟩, ⟨ht, _⟩, rfl⟩; exact ⟨t, ht, rfl⟩) hseg.isClosed)
    exact isCompact_closure_image_add hK_left (isCompact_closure_smul_cyl hN.2.2)

/-- Linear scaling homotopy $H_\lambda(u) = \lambda N(u)$ of an $L$-compact map is $L$-compact. -/
theorem IsLCompactOn.smulHomotopy {L : X →L[ℝ] Z} {S : MawhinDecomposition L} {N : X → Z}
    {O : Set X} (hN : IsLCompactOn S N O) : IsLCompactHomotopyOn S (fun t u ↦ t • N u) O := by
  simpa using hN.affineHomotopy 0

end LCompactness

section CoincidenceDegree

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Mawhin's coincidence degree $\deg_L(N, \mathcal{O}, 0) \in \mathbb{Z}$, defined as the
Granas–Leray–Schauder fixed-point index of `mawhinAuxMap S N` on $\mathcal{O}$. -/
noncomputable def mawhinCoincidenceDegree {L : X →L[ℝ] Z} (S : MawhinDecomposition L)
    (N : X → Z) (O : Set X) : ℤ :=
  Dynamics.leraySchauderIndex (mawhinAuxMap S N) O

/-- Definitional unfolding of `mawhinCoincidenceDegree`. -/
theorem mawhinCoincidenceDegree_def {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z)
    (O : Set X) :
    mawhinCoincidenceDegree S N O = Dynamics.leraySchauderIndex (mawhinAuxMap S N) O := rfl

/-- Pointwise congruence of `mawhinCoincidenceDegree` on $\mathcal{O}$. -/
theorem mawhinCoincidenceDegree_congr_eqOn {L : X →L[ℝ] Z} (S : MawhinDecomposition L)
    {N₁ N₂ : X → Z} {O : Set X} (h : Set.EqOn N₁ N₂ O) :
    mawhinCoincidenceDegree S N₁ O = mawhinCoincidenceDegree S N₂ O :=
  Dynamics.leraySchauderIndex_congr_eqOn fun u hu ↦ by simp [mawhinAuxMap_def, h hu]

/-- Vanishing of `mawhinCoincidenceDegree` on the empty domain $\emptyset$. -/
@[simp, grind =]
theorem mawhinCoincidenceDegree_empty {L : X →L[ℝ] Z} (S : MawhinDecomposition L) (N : X → Z) :
    mawhinCoincidenceDegree S N (∅ : Set X) = 0 :=
  Dynamics.leraySchauderIndex_empty _

/-- Isomorphism reduction: for $e : X \xrightarrow{\sim} Z$, Mawhin's coincidence degree equals the
Leray–Schauder fixed-point index of $e^{-1} \circ N$. -/
@[simp]
theorem mawhinCoincidenceDegree_ofEquiv (e : X ≃L[ℝ] Z) (N : X → Z) (O : Set X) :
    mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) N O =
      Dynamics.leraySchauderIndex (e.symm ∘ N) O := by
  rw [mawhinCoincidenceDegree_def, mawhinAuxMap_ofEquiv_eq]

/-- Excision property of `mawhinCoincidenceDegree` for open subsets $V \subseteq \mathcal{O}$
containing all solutions of $L u = N(u)$ in $\mathcal{O}$. -/
theorem mawhinCoincidenceDegree_excision {L : X →L[ℝ] Z} {S : MawhinDecomposition L}
    {N : X → Z} {O V : Set X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hN : IsLCompactOn S N O) (hfr : ∀ u ∈ frontier O, L u ≠ N u)
    (hV_open : IsOpen V) (hVO : V ⊆ O) (hsol : ∀ u ∈ O, L u = N u → u ∈ V) :
    mawhinCoincidenceDegree S N O = mawhinCoincidenceDegree S N V :=
  Dynamics.leraySchauderIndex_excision
    (isCompactAdmissibleOn_mawhinAuxMap hO_open hO_bdd hN hfr) hV_open hVO
    fun u ⟨huO, hfix⟩ ↦ hsol u huO ((mawhinAuxMap_fixed_iff S N u).mp hfix)

/-- Binary domain additivity of `mawhinCoincidenceDegree` on disjoint open subsets
$\mathcal{O}_1, \mathcal{O}_2 \subseteq \mathcal{O}$ covering all solutions in $\mathcal{O}$. -/
theorem mawhinCoincidenceDegree_additivity {L : X →L[ℝ] Z} {S : MawhinDecomposition L}
    {N : X → Z} {O O₁ O₂ : Set X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hN : IsLCompactOn S N O) (hfr : ∀ u ∈ frontier O, L u ≠ N u)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hsub₁ : O₁ ⊆ O) (hsub₂ : O₂ ⊆ O)
    (hdisj : Disjoint O₁ O₂) (hcov : ∀ u ∈ O, L u = N u → u ∈ O₁ ∪ O₂) :
    mawhinCoincidenceDegree S N O =
      mawhinCoincidenceDegree S N O₁ + mawhinCoincidenceDegree S N O₂ :=
  Dynamics.leraySchauderIndex_additivity
    (isCompactAdmissibleOn_mawhinAuxMap hO_open hO_bdd hN hfr) hO₁ hO₂ hsub₁ hsub₂ hdisj
    fun u ⟨huO, hfix⟩ ↦ hcov u huO ((mawhinAuxMap_fixed_iff S N u).mp hfix)

/-- Kronecker existence property: if $\mathcal{O}$ is bounded and open, $N$ is $L$-compact on
$\overline{\mathcal{O}}$ without boundary coincidences, and $\deg_L(N, \mathcal{O}, 0) \ne 0$, then
$L u = N(u)$ has at least one solution $u \in \mathcal{O}$. -/
theorem exists_coincidence_of_mawhinCoincidenceDegree_ne_zero {L : X →L[ℝ] Z}
    {S : MawhinDecomposition L} {N : X → Z} {O : Set X}
    (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (hN : IsLCompactOn S N O)
    (hfr : ∀ u ∈ frontier O, L u ≠ N u) (hdeg : mawhinCoincidenceDegree S N O ≠ 0) :
    ∃ u ∈ O, L u = N u := by
  obtain ⟨u, huO, hfix⟩ := Dynamics.exists_fixedPoint_of_leraySchauderIndex_ne_zero
    (isCompactAdmissibleOn_mawhinAuxMap hO_open hO_bdd hN hfr) hdeg
  exact ⟨u, huO, (mawhinAuxMap_fixed_iff S N u).mp hfix⟩

/-- Homotopy invariance of `mawhinCoincidenceDegree` along an $L$-compact homotopy free of
solutions on $\partial \mathcal{O}$. -/
theorem mawhinCoincidenceDegree_homotopy {L : X →L[ℝ] Z} {S : MawhinDecomposition L}
    {H : ℝ → X → Z} {O : Set X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hH : IsLCompactHomotopyOn S H O)
    (hfr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier O, L u ≠ H t u) :
    mawhinCoincidenceDegree S (H 0) O = mawhinCoincidenceDegree S (H 1) O :=
  Dynamics.leraySchauderIndex_homotopy
    (isCompactAdmissibleHomotopyOn_mawhinAuxMap hO_open hO_bdd hH hfr)

/-- Along the scaling ray $L u = \lambda N(u)$ ($\lambda \in [0, 1]$), absence of boundary
solutions identifies $\deg_L(N, \mathcal{O}, 0)$ with $\deg_L(0, \mathcal{O}, 0)$. -/
theorem mawhinCoincidenceDegree_eq_zero_map_of_ray_frontier {L : X →L[ℝ] Z}
    {S : MawhinDecomposition L} {N : X → Z} {O : Set X}
    (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (hN : IsLCompactOn S N O)
    (hfr : ∀ u ∈ frontier O, ∀ lam ∈ Set.Icc (0 : ℝ) 1, L u ≠ lam • N u) :
    mawhinCoincidenceDegree S N O = mawhinCoincidenceDegree S (fun _ ↦ 0) O := by
  simpa using (mawhinCoincidenceDegree_homotopy hO_open hO_bdd hN.smulHomotopy
    fun lam hlam u hu ↦ hfr u hu lam hlam).symm

/-- Mawhin's coincidence theorem: if $\mathcal{O} \subseteq X$ is bounded and open, $N$ is
$L$-compact on $\overline{\mathcal{O}}$, $L u \ne \lambda N(u)$ for every $u \in \partial
\mathcal{O}$ and $\lambda \in [0, 1]$, and $\deg_L(N, \mathcal{O}, 0) \ne 0$, then there exists
$u \in \mathcal{O}$ such that $L u = N(u)$. -/
theorem mawhin_coincidence_theorem {L : X →L[ℝ] Z} {S : MawhinDecomposition L} {N : X → Z}
    {O : Set X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (hN : IsLCompactOn S N O)
    (hfr : ∀ u ∈ frontier O, ∀ lam ∈ Set.Icc (0 : ℝ) 1, L u ≠ lam • N u)
    (hdeg : mawhinCoincidenceDegree S N O ≠ 0) : ∃ u ∈ O, L u = N u :=
  exists_coincidence_of_mawhinCoincidenceDegree_ne_zero hO_open hO_bdd hN
    (fun u hu ↦ by simpa using hfr u hu 1 ⟨zero_le_one, le_rfl⟩) hdeg

/-- Gaines–Mawhin continuation reduction onto $\ker L$: if $L u \ne \lambda N(u)$ for all
$u \in \partial \mathcal{O}$ and $\lambda \in (0, 1]$, and $Q N(u) \ne 0$ for all
$u \in \partial \mathcal{O} \cap \ker L$, then $\deg_L(N, \mathcal{O}, 0)$ equals the
Leray–Schauder index of $u \mapsto P u + \Lambda Q N(u)$ on $\mathcal{O}$. -/
theorem mawhinCoincidenceDegree_eq_ker_map_of_continuation {L : X →L[ℝ] Z}
    {S : MawhinDecomposition L} {N : X → Z} {O : Set X}
    (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (hN : IsLCompactOn S N O)
    (hfr_pos : ∀ u ∈ frontier O, ∀ lam ∈ Set.Ioc (0 : ℝ) 1, L u ≠ lam • N u)
    (hfr_ker : ∀ u ∈ frontier O, u ∈ L.ker → S.projCoker (N u) ≠ 0) :
    mawhinCoincidenceDegree S N O =
      Dynamics.leraySchauderIndex
        (fun u ↦ S.projKer u +
          (S.orientationEquiv ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩ : X)) O := by
  have : FiniteDimensional ℝ L.ker := S.finite_ker
  let cyl : Set (ℝ × X) := Set.Icc (0 : ℝ) 1 ×ˢ closure O
  let G : ℝ → X → X := fun t u ↦ S.projKer u +
    (S.orientationEquiv ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩ : X) +
    t • S.rightInv (N u)
  have hNp : ContinuousOn (fun p : ℝ × X ↦ N p.2) cyl :=
    hN.1.comp continuousOn_snd fun _ hp ↦ hp.2
  have hG_cont : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) cyl :=
    ((S.projKer.continuous.comp_continuousOn continuousOn_snd).add
      ((continuous_subtype_val.comp (S.orientationEquiv.continuous.comp
        S.projCoker.rangeRestrict.continuous)).comp_continuousOn hNp)).add
      (continuousOn_fst.smul (S.rightInv.continuous.comp_continuousOn hNp))
  have hK1 : IsCompact (closure ((fun p : ℝ × X ↦ S.projKer p.2) '' cyl)) :=
    isCompact_closure_image_of_bounded_mem_submodule L.ker
      (fun p _ ↦ S.range_projKer ▸ LinearMap.mem_range_self S.projKer.toLinearMap p.2)
      ((S.projKer.lipschitzWith.isBounded_image hO_bdd.closure).subset
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp.2, rfl⟩))
  have hK2 : IsCompact (closure ((fun p : ℝ × X ↦
      (S.orientationEquiv ⟨S.projCoker (N p.2), LinearMap.mem_range_self _ _⟩ : X)) '' cyl)) :=
    isCompact_closure_orientation_image S (F := fun p : ℝ × X ↦ N p.2)
      (hN.2.1.subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp.2, rfl⟩))
  have hadm := isCompact_homotopy_fixed_of_no_frontier hO_open hG_cont
    (isCompact_closure_image_add (isCompact_closure_image_add hK1 hK2)
      (isCompact_closure_smul_cyl hN.2.2))
    fun t ht u hu hfix ↦ by
      let q : S.projCoker.range := ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩
      let w : L.ker := S.orientationEquiv q
      have hP : S.projKer (G t u) = S.projKer u := congrArg S.projKer hfix
      have hw0_coe : w.1 = 0 := by
        change S.projKer (S.projKer u + w.1 + t • S.rightInv (N u)) = S.projKer u at hP
        rw [map_add, map_add, S.projKer_projKer, S.projKer_eq_self_of_mem_ker w.2, map_smul,
          S.projKer_rightInv, smul_zero, add_zero, add_eq_left] at hP
        exact hP
      have hQ0 : S.projCoker (N u) = 0 :=
        congrArg Subtype.val (S.orientationEquiv.injective
          ((Subtype.ext hw0_coe : w = 0).trans (map_zero _).symm))
      have hu_eq : u = S.projKer u + t • S.rightInv (N u) := by
        have hfix' : S.projKer u + w.1 + t • S.rightInv (N u) = u := hfix
        rw [hw0_coe, add_zero] at hfix'; exact hfix'.symm
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [zero_smul, add_zero] at hu_eq
        exact hfr_ker u hu
          (hu_eq ▸ S.range_projKer ▸ LinearMap.mem_range_self S.projKer.toLinearMap u) hQ0
      · have hLu : L u = t • N u := by
          conv_lhs => rw [hu_eq]
          rw [map_add, map_smul, S.apply_projKer, zero_add, S.apply_rightInv, hQ0, sub_zero]
        exact hfr_pos u hu t ⟨ht_pos, ht.2⟩ hLu
  have hhom := (Dynamics.leraySchauderIndex_homotopy hadm).symm
  have hG0 : G 0 = fun u ↦ S.projKer u +
      (S.orientationEquiv ⟨S.projCoker (N u), LinearMap.mem_range_self _ _⟩ : X) := by
    ext u; simp [G]
  have hG1 : G 1 = mawhinAuxMap S N := by ext u; simp [G, mawhinAuxMap_def]
  rwa [hG1, hG0] at hhom

/-- Anchored nonresonant continuation theorem: for an isomorphism $e : X \xrightarrow{\sim} Z$,
bounded open $\mathcal{O} \subseteq X$, anchor $u_0 \in \mathcal{O}$, and $e$-compact $N$, if
$e u \ne (1 - \lambda) e u_0 + \lambda N(u)$ on $\partial \mathcal{O} \times [0, 1]$, then
$\deg_e(N, \mathcal{O}, 0) = 1$ and $\exists u \in \mathcal{O},\, e u = N(u)$. -/
theorem mawhin_nonresonant_continuation_of_anchor (e : X ≃L[ℝ] Z) {N : X → Z} {O : Set X}
    {u₀ : X} (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (hu₀ : u₀ ∈ O)
    (hN : IsLCompactOn (MawhinDecomposition.ofEquiv e) N O)
    (hfr : ∀ u ∈ frontier O, ∀ lam ∈ Set.Icc (0 : ℝ) 1, e u ≠ (1 - lam) • e u₀ + lam • N u) :
    mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) N O = 1 ∧ ∃ u ∈ O, e u = N u := by
  let H : ℝ → X → Z := fun lam u ↦ (1 - lam) • e u₀ + lam • N u
  have hhom := mawhinCoincidenceDegree_homotopy hO_open hO_bdd (hN.affineHomotopy (e u₀))
    fun lam hlam u hu ↦ hfr u hu lam hlam
  have hH0 : mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) (H 0) O = 1 := by
    rw [mawhinCoincidenceDegree_ofEquiv]
    have hconst : (e.symm ∘ H 0) = fun _ : X ↦ u₀ := by ext u; simp [H]
    rw [hconst]; exact Dynamics.leraySchauderIndex_const_of_mem hO_open hu₀
  have hH1 : H 1 = N := by ext u; simp [H]
  have hdeg : mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) N O = 1 := by
    rw [← hH1, ← hhom, hH0]
  exact ⟨hdeg, exists_coincidence_of_mawhinCoincidenceDegree_ne_zero hO_open hO_bdd hN
    (fun u hu ↦ by simpa using hfr u hu 1 ⟨zero_le_one, le_rfl⟩) (by rw [hdeg]; exact one_ne_zero)⟩

/-- Nonresonant continuation theorem when $0 \in \mathcal{O}$: for $e : X \xrightarrow{\sim} Z$,
bounded open $\mathcal{O} \ni 0$, and $e$-compact $N$, if $e u \ne \lambda N(u)$ on
$\partial \mathcal{O} \times [0, 1]$, then $\deg_e(N, \mathcal{O}, 0) = 1$ and
$\exists u \in \mathcal{O},\, e u = N(u)$. -/
theorem mawhin_nonresonant_continuation_of_zero_mem (e : X ≃L[ℝ] Z) {N : X → Z} {O : Set X}
    (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O) (h0 : (0 : X) ∈ O)
    (hN : IsLCompactOn (MawhinDecomposition.ofEquiv e) N O)
    (hfr : ∀ u ∈ frontier O, ∀ lam ∈ Set.Icc (0 : ℝ) 1, e u ≠ lam • N u) :
    mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) N O = 1 ∧ ∃ u ∈ O, e u = N u :=
  mawhin_nonresonant_continuation_of_anchor e hO_open hO_bdd h0 hN
    (fun u hu lam hlam ↦ by simpa using hfr u hu lam hlam)

/-- In any nontrivial real normed space $X$, the open annulus
$\{u \in X \mid \rho < \|u\| < R\}$ is nonempty whenever $0 \le \rho < R$. -/
theorem nonempty_openAnnulus [Nontrivial X] {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    (Dynamics.openAnnulus ρ R : Set X).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (ρ + R) / (2 * ‖v‖)
  have hc_nonneg : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  refine ⟨c • v, ?_⟩
  rw [Dynamics.mem_openAnnulus_iff, norm_smul, Real.norm_of_nonneg hc_nonneg]
  have hnorm : c * ‖v‖ = (ρ + R) / 2 := by dsimp [c]; field_simp [hv_pos.ne']
  rw [hnorm]; constructor <;> linarith

/-- On any open annulus $\{u \in X \mid \rho < \|u\| < R\}$ with $0 \le \rho$, the Mawhin
coincidence degree of $N = 0$ with respect to an isomorphism $e : X \xrightarrow{\sim} Z$ vanishes.
-/
theorem mawhinCoincidenceDegree_zero_openAnnulus (e : X ≃L[ℝ] Z) {ρ R : ℝ} (hρ : 0 ≤ ρ) :
    mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) (fun _ ↦ 0)
      (Dynamics.openAnnulus ρ R) = 0 := by
  rw [mawhinCoincidenceDegree_ofEquiv]
  have h0 : (e.symm ∘ fun _ : X ↦ (0 : Z)) = fun _ : X ↦ (0 : X) := by ext; simp
  rw [h0]
  exact Dynamics.leraySchauderIndex_const_of_notMem (Dynamics.isOpen_openAnnulus ρ R)
    (Dynamics.zero_notMem_openAnnulus hρ)

/-- Counterexample for positive inner radius $0 < \rho < R$ in a nontrivial real normed space $X$:
the open annulus $\Omega(\rho, R) = \{u \in X \mid \rho < \|u\| < R\}$ is nonempty, excludes $0$,
satisfies $e u \ne 0$ everywhere on $\partial \Omega(\rho, R)$, and has Mawhin coincidence degree
$\deg_e(0, \Omega(\rho, R), 0) = 0$ (rather than $1$). -/
theorem mawhinCoincidenceDegree_zero_openAnnulus_eq_zero [Nontrivial X] (e : X ≃L[ℝ] Z)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    (Dynamics.openAnnulus ρ R : Set X).Nonempty ∧
      (0 : X) ∉ (Dynamics.openAnnulus ρ R : Set X) ∧
      (∀ u ∈ frontier (Dynamics.openAnnulus ρ R : Set X), e u ≠ 0) ∧
      mawhinCoincidenceDegree (MawhinDecomposition.ofEquiv e) (fun _ ↦ 0)
        (Dynamics.openAnnulus ρ R) = 0 := by
  refine ⟨nonempty_openAnnulus hρ.le hρR, Dynamics.zero_notMem_openAnnulus hρ.le, ?_,
    mawhinCoincidenceDegree_zero_openAnnulus e hρ.le⟩
  intro u hu he0
  have hu0 : u = 0 := e.map_eq_zero_iff.mp he0
  have hcl : closure (Dynamics.openAnnulus ρ R : Set X) ⊆ {x : X | ρ ≤ ‖x‖} :=
    closure_minimal (fun x hx ↦ (Dynamics.mem_openAnnulus_iff.mp hx).1.le)
      (isClosed_le continuous_const continuous_norm)
  have hle : ρ ≤ ‖u‖ := hcl hu.1
  rw [hu0, norm_zero] at hle; linarith

end CoincidenceDegree

end Papers.arxiv_2511_14170
