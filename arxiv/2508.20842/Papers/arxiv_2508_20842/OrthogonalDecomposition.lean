module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Sanjay More, "On Generalized
   Rickart $*$-rings", arXiv:2508.20842 (v1), https://arxiv.org/abs/2508.20842. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2508_20842.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Decomposition of Projections in Generalized Rickart $*$-Rings

This module formalizes the orthogonal decomposition theory for pairs of $*$-projections from the
concluding result of Section 4 of Anil Khairnar and Sanjay More, *"On Generalized Rickart
$*$-rings"* (`arXiv:2508.20842v1`), in Lean under standard Lean axioms, including sharp repaired
decomposition theorems and a counterexample to the unamended generalized Rickart statement.

Given $*$-projections $e, f$ in a $*$-ring $R$, an orthogonal projection decomposition consists of
$*$-projections $e', e'', f', f'' \in R$ satisfying $e' e'' = 0$, $e = e' + e''$, $f' f'' = 0$,
$f = f' + f''$, $e' \sim f'$, and $e f'' = f e'' = 0$.

## Main declarations

* `Papers.arxiv_2508_20842.IsOrthogonalProjDecomp`,
  `Papers.arxiv_2508_20842.HasOrthogonalProjDecomp`,
  `Papers.arxiv_2508_20842.IsOrthogonalProjDecomp.symm`,
  `Papers.arxiv_2508_20842.HasOrthogonalProjDecomp.symm`: explicit witness and existential
  orthogonal projection decomposition predicates on $*$-rings, together with symmetry, reflexivity,
  and orthogonal-pair constructors.
* `Papers.arxiv_2508_20842.isOrthogonalProjDecomp_of_isGLB`,
  `Papers.arxiv_2508_20842.hasOrthogonalProjDecomp_of_isGLB`,
  `Papers.arxiv_2508_20842.hasOrthogonalProjDecomp_of_forall_exists_isGLB`: first sharp repair
  showing that in any unital $*$-ring satisfying the parallelogram law, existence of the binary
  projection meets $e \wedge (1 - f)$ and $(1 - e) \wedge f$ yields an orthogonal decomposition
  with $e'' = e \wedge (1 - f)$, $e' = e - e''$, $f'' = (1 - e) \wedge f$, and $f' = f - f''$.
* `Papers.arxiv_2508_20842.isOrthogonalProjDecomp_of_isLeftProj_isRightProj`,
  `Papers.arxiv_2508_20842.hasOrthogonalProjDecomp_of_isLeftProj_isRightProj`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.hasOrthogonalProjDecomp_of_stabilized`,
  `Papers.arxiv_2508_20842.IsRickartStarRing.exists_isGLB`,
  `Papers.arxiv_2508_20842.IsRickartStarRing.hasOrthogonalProjDecomp`,
  `Papers.arxiv_2508_20842.IsGenRickartStarRing.hasOrthogonalProjDecomp_of_isReduced`,
  `Papers.arxiv_2508_20842.hasOrthogonalProjDecomp_of_isIdempotentCentral`: index-$1$ left/right
  projection repair, unconditional binary projection meets and orthogonal decompositions in unital
  Rickart $*$-rings (and reduced generalized Rickart $*$-rings) satisfying the parallelogram law,
  and unconditional orthogonal decompositions in abelian unital $*$-rings.
* `Papers.arxiv_2508_20842.cylindricalRat`, `Papers.arxiv_2508_20842.CantorKernel`,
  `Papers.arxiv_2508_20842.CantorTrivExt`,
  `Papers.arxiv_2508_20842.instIsGenRickartStarRingCantorTrivExt`,
  `Papers.arxiv_2508_20842.hasParallelogramLaw_cantorTrivExt`,
  `Papers.arxiv_2508_20842.not_hasOrthogonalProjDecomp_cantorProjE_cantorProjF`,
  `Papers.arxiv_2508_20842.counterexample_orthogonalProjDecomp_genRickart`: trivial square-zero
  extension of locally constant rational functions on the Cantor space $\{0, 1\}^{\mathbb{N}}$ by
  finitely supported rational kernels, forming a unital generalized Rickart $*$-ring with the
  parallelogram law in which two explicit projections fail to admit an orthogonal decomposition.

## Source correspondence

* `OnGeneralizedRickartrings.tex` (`arXiv:2508.20842v1`):
  * Section 4, Proposition 4.9 (lines 732–740): orthogonal decomposition predicate formalized in
    `IsOrthogonalProjDecomp` and `HasOrthogonalProjDecomp`; sharp repaired statements proved in
    `hasOrthogonalProjDecomp_of_isGLB`, `hasOrthogonalProjDecomp_of_forall_exists_isGLB`,
    `hasOrthogonalProjDecomp_of_isLeftProj_isRightProj`,
    `IsGenRickartStarRing.hasOrthogonalProjDecomp_of_stabilized`,
    `IsRickartStarRing.hasOrthogonalProjDecomp`, and
    `hasOrthogonalProjDecomp_of_isIdempotentCentral`; counterexample to the unamended statement
    proved in `not_hasOrthogonalProjDecomp_cantorProjE_cantorProjF` and
    `counterexample_orthogonalProjDecomp_genRickart`.

## Formalization Notes

1. **Section 4, Proposition 4.9 (`arXiv:2508.20842v1`, lines 732–740)**: The statement asserts that
   in every generalized Rickart $*$-ring $R$ satisfying the parallelogram law, any two projections
   $e, f \in R$ admit an orthogonal decomposition $e = e' + e''$, $f = f' + f''$ with $e' \sim f'$
   and $e f'' = f e'' = 0$. The proof sets $e' = \mathrm{GLP}(e f)$ and $f' = \mathrm{GRP}(e f)$,
   writes $e f = e' f'$, invokes Proposition 4.2, and writes
   $(e - e') e f = e f - e' e f = 0$. When $e f \neq 0$ satisfies $(e f)^2 = 0$, both
   $\mathrm{GLP}(e f)$ and $\mathrm{GRP}(e f)$ vanish at exponent $n = 2$, so $e' f' = 0 \neq e f$
   and $(e - e') e f = e f \neq 0$. Moreover, the statement itself does not hold without additional
   assumptions: `CantorTrivExt` is a unital generalized Rickart $*$-ring (with exponent $n = 2$ for
   every element) satisfying `HasParallelogramLaw`, yet its projections `cantorProjE` and
   `cantorProjF` satisfy `¬ HasOrthogonalProjDecomp cantorProjE cantorProjF` (and the binary meet
   `cantorProjE ∧ (1 - cantorProjF)` fails to exist in `StarProjection CantorTrivExt`). The
   conclusion holds whenever the binary meets $e \wedge (1 - f)$ and $(1 - e) \wedge f$ exist
   (`hasOrthogonalProjDecomp_of_isGLB`), whenever $\mathrm{LP}(e f)$ and $\mathrm{RP}(e f)$ exist at
   exponent $n = 1$ (`hasOrthogonalProjDecomp_of_isLeftProj_isRightProj`, in particular in every
   Rickart $*$-ring via `IsRickartStarRing.hasOrthogonalProjDecomp`), and in every abelian unital
   $*$-ring (`hasOrthogonalProjDecomp_of_isIdempotentCentral`).
-/

public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Orthogonal Projection Decomposition Predicate -/

section Predicate
variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- `IsOrthogonalProjDecomp e f e' e'' f' f''` states that $(e', e'', f', f'')$ is an orthogonal
$*$-projection decomposition of $(e, f)$ in $R$: $e', e'', f', f''$ are $*$-projections satisfying
$e' e'' = 0$, $e = e' + e''$, $f' f'' = 0$, $f = f' + f''$, $e' \sim f'$, $e f'' = 0$, and
$f e'' = 0$. -/
def IsOrthogonalProjDecomp (e f e' e'' f' f'' : R) : Prop :=
  IsStarProjection e' ∧ IsStarProjection e'' ∧ e' * e'' = 0 ∧ e = e' + e'' ∧
    IsStarProjection f' ∧ IsStarProjection f'' ∧ f' * f'' = 0 ∧ f = f' + f'' ∧
    ProjEquiv e' f' ∧ e * f'' = 0 ∧ f * e'' = 0

/-- Definitional unfolding of `IsOrthogonalProjDecomp`. -/
theorem isOrthogonalProjDecomp_def (e f e' e'' f' f'' : R) :
    IsOrthogonalProjDecomp e f e' e'' f' f'' =
      (IsStarProjection e' ∧ IsStarProjection e'' ∧ e' * e'' = 0 ∧ e = e' + e'' ∧
        IsStarProjection f' ∧ IsStarProjection f'' ∧ f' * f'' = 0 ∧ f = f' + f'' ∧
        ProjEquiv e' f' ∧ e * f'' = 0 ∧ f * e'' = 0) := by rfl

/-- Characterization of `IsOrthogonalProjDecomp`. -/
@[grind =] theorem isOrthogonalProjDecomp_iff {e f e' e'' f' f'' : R} :
    IsOrthogonalProjDecomp e f e' e'' f' f'' ↔
      IsStarProjection e' ∧ IsStarProjection e'' ∧ e' * e'' = 0 ∧ e = e' + e'' ∧
        IsStarProjection f' ∧ IsStarProjection f'' ∧ f' * f'' = 0 ∧ f = f' + f'' ∧
        ProjEquiv e' f' ∧ e * f'' = 0 ∧ f * e'' = 0 := by rfl

/-- Symmetry of explicit orthogonal projection decompositions. -/
@[symm] theorem IsOrthogonalProjDecomp.symm {e f e' e'' f' f'' : R}
    (h : IsOrthogonalProjDecomp e f e' e'' f' f'') :
    IsOrthogonalProjDecomp f e f' f'' e' e'' := by
  obtain ⟨he', he'', he_orth, he_sum, hf', hf'', hf_orth, hf_sum, heq, hef'', hfe''⟩ := h
  exact ⟨hf', hf'', hf_orth, hf_sum, he', he'', he_orth, he_sum, heq.symm, hfe'', hef''⟩

/-- If $p$ and $q$ are $*$-projections with $p q = 0$, then $q p = 0$ as well. -/
private theorem mul_comm_zero_of_isStarProjection {p q : R} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = 0) : q * p = 0 := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, star_zero] using
    congrArg star hpq

/-- The sum $p + q$ of orthogonal $*$-projections ($p q = 0$) is a $*$-projection. -/
private theorem isStarProjection_add_of_mul_eq_zero {p q : R} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = 0) : IsStarProjection (p + q) := by
  have hqp : q * p = 0 := mul_comm_zero_of_isStarProjection hp hq hpq
  rw [isStarProjection_iff']
  refine ⟨?_, by rw [star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩
  calc (p + q) * (p + q) = p * p + p * q + (q * p + q * q) := by
        rw [add_mul, mul_add, mul_add, add_assoc]
    _ = p + q := by
        rw [hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, hpq, hqp, add_zero, zero_add]

/-- The first decomposed element $e$ in `IsOrthogonalProjDecomp` is a $*$-projection. -/
theorem IsOrthogonalProjDecomp.isStarProjection_left {e f e' e'' f' f'' : R}
    (h : IsOrthogonalProjDecomp e f e' e'' f' f'') : IsStarProjection e := by
  obtain ⟨he', he'', he_orth, rfl, -⟩ := h
  exact isStarProjection_add_of_mul_eq_zero he' he'' he_orth

/-- The second decomposed element $f$ in `IsOrthogonalProjDecomp` is a $*$-projection. -/
theorem IsOrthogonalProjDecomp.isStarProjection_right {e f e' e'' f' f'' : R}
    (h : IsOrthogonalProjDecomp e f e' e'' f' f'') : IsStarProjection f :=
  h.symm.isStarProjection_left

/-- `HasOrthogonalProjDecomp e f` states that $e$ and $f$ admit an orthogonal $*$-projection
decomposition $e = e' + e''$, $f = f' + f''$ with $e' e'' = 0$, $f' f'' = 0$, $e' \sim f'$,
$e f'' = 0$, and $f e'' = 0$. -/
def HasOrthogonalProjDecomp (e f : R) : Prop :=
  ∃ e' e'' f' f'' : R, IsOrthogonalProjDecomp e f e' e'' f' f''

/-- Definitional unfolding of `HasOrthogonalProjDecomp`. -/
theorem hasOrthogonalProjDecomp_def (e f : R) :
    HasOrthogonalProjDecomp e f =
      (∃ e' e'' f' f'' : R, IsOrthogonalProjDecomp e f e' e'' f' f'') := by rfl

/-- Characterization of `HasOrthogonalProjDecomp`. -/
@[grind =] theorem hasOrthogonalProjDecomp_iff {e f : R} :
    HasOrthogonalProjDecomp e f ↔
      ∃ e' e'' f' f'' : R, IsOrthogonalProjDecomp e f e' e'' f' f'' := by rfl

/-- Symmetry of `HasOrthogonalProjDecomp`. -/
@[symm] theorem HasOrthogonalProjDecomp.symm {e f : R} (h : HasOrthogonalProjDecomp e f) :
    HasOrthogonalProjDecomp f e := by
  obtain ⟨e', e'', f', f'', hdecomp⟩ := h
  exact ⟨f', f'', e', e'', hdecomp.symm⟩

/-- Every $*$-projection admits a trivial orthogonal decomposition with itself ($e' = f' = e$,
$e'' = f'' = 0$). -/
theorem HasOrthogonalProjDecomp.refl {e : R} (he : IsStarProjection e) :
    HasOrthogonalProjDecomp e e :=
  ⟨e, 0, e, 0, he, .zero R, mul_zero e, (add_zero e).symm, he, .zero R, mul_zero e,
    (add_zero e).symm, ProjEquiv.refl he, mul_zero e, mul_zero e⟩

/-- Orthogonal $*$-projections ($e f = 0$) admit the orthogonal decomposition $e' = f' = 0$,
$e'' = e$, $f'' = f$. -/
theorem HasOrthogonalProjDecomp.of_mul_eq_zero {e f : R} (he : IsStarProjection e)
    (hf : IsStarProjection f) (hef : e * f = 0) : HasOrthogonalProjDecomp e f :=
  ⟨0, e, 0, f, .zero R, he, zero_mul e, (zero_add e).symm, .zero R, hf, zero_mul f,
    (zero_add f).symm, ProjEquiv.refl (.zero R), hef,
    mul_comm_zero_of_isStarProjection he hf hef⟩

end Predicate

/-! ### 2. Repair 1: Orthogonal Decomposition from Binary Projection Meets -/

section MeetRepair
variable {R : Type*} [Ring R] [StarRing R]

/-- In any unital $*$-ring satisfying `HasParallelogramLaw`, if $m_1 = e \wedge (1 - f)$ and
$m_2 = (1 - e) \wedge f$ exist in `StarProjection R`, then $(e - m_1, m_1, f - m_2, m_2)$ is an
orthogonal $*$-projection decomposition of $(e, f)$. -/
theorem isOrthogonalProjDecomp_of_isGLB (hpar : HasParallelogramLaw R)
    {e f m₁ m₂ : StarProjection R} (hm₁ : IsGLB {e, f.compl} m₁) (hm₂ : IsGLB {e.compl, f} m₂) :
    IsOrthogonalProjDecomp (e : R) (f : R)
      ((e : R) - (m₁ : R)) (m₁ : R) ((f : R) - (m₂ : R)) (m₂ : R) := by
  have hm₁e : m₁ ≤ e := hm₁.1 (by simp)
  have hm₁fc : m₁ ≤ f.compl := hm₁.1 (by simp)
  have hm₂ec : m₂ ≤ e.compl := hm₂.1 (by simp)
  have hm₂f : m₂ ≤ f := hm₂.1 (by simp)
  have he'_proj : IsStarProjection ((e : R) - (m₁ : R)) :=
    StarProjection.sub_isStarProjection_of_le hm₁e
  have hf'_proj : IsStarProjection ((f : R) - (m₂ : R)) :=
    StarProjection.sub_isStarProjection_of_le hm₂f
  have he_orth : ((e : R) - (m₁ : R)) * (m₁ : R) = 0 := by
    rw [sub_mul, ← StarProjection.le_iff_mul_left.mp hm₁e, m₁.mul_self, sub_self]
  have hf_orth : ((f : R) - (m₂ : R)) * (m₂ : R) = 0 := by
    rw [sub_mul, ← StarProjection.le_iff_mul_left.mp hm₂f, m₂.mul_self, sub_self]
  have hef'' : (e : R) * (m₂ : R) = 0 := by
    have h := StarProjection.le_iff_mul_left.mp hm₂ec
    rw [StarProjection.coe_compl, sub_mul, one_mul] at h
    exact sub_eq_self.mp h.symm
  have hfe'' : (f : R) * (m₁ : R) = 0 := by
    have h := StarProjection.le_iff_mul_left.mp hm₁fc
    rw [StarProjection.coe_compl, sub_mul, one_mul] at h
    exact sub_eq_self.mp h.symm
  have hm₂_compl : IsGLB {e.compl, f.compl.compl} m₂.compl.compl := by
    simpa only [StarProjection.compl_compl] using hm₂
  have hj : IsLUB {e, f.compl} m₂.compl :=
    StarProjection.isGLB_compl_iff_isLUB.mp hm₂_compl
  have heq_raw : ProjEquiv ((e : R) - (m₁ : R)) ((m₂.compl : R) - (f.compl : R)) :=
    (hasParallelogramLaw_def R).mp hpar e f.compl m₁ m₂.compl hm₁ hj
  have hsub_eq : (m₂.compl : R) - (f.compl : R) = (f : R) - (m₂ : R) := by
    rw [StarProjection.coe_compl, StarProjection.coe_compl]; abel
  rw [hsub_eq] at heq_raw
  exact ⟨he'_proj, m₁.coe_isStarProjection, he_orth, (sub_add_cancel _ _).symm,
    hf'_proj, m₂.coe_isStarProjection, hf_orth, (sub_add_cancel _ _).symm,
    heq_raw, hef'', hfe''⟩

/-- In any unital $*$-ring satisfying `HasParallelogramLaw`, existence of the binary meets
$e \wedge (1 - f)$ and $(1 - e) \wedge f$ in `StarProjection R` implies `HasOrthogonalProjDecomp`
for $(e, f)$. -/
theorem hasOrthogonalProjDecomp_of_isGLB (hpar : HasParallelogramLaw R)
    {e f m₁ m₂ : StarProjection R} (hm₁ : IsGLB {e, f.compl} m₁) (hm₂ : IsGLB {e.compl, f} m₂) :
    HasOrthogonalProjDecomp (e : R) (f : R) :=
  ⟨_, _, _, _, isOrthogonalProjDecomp_of_isGLB hpar hm₁ hm₂⟩

/-- In any unital $*$-ring satisfying `HasParallelogramLaw` in which every pair of bundled
$*$-projections admits a greatest lower bound, every pair of $*$-projections admits an orthogonal
decomposition. -/
theorem hasOrthogonalProjDecomp_of_forall_exists_isGLB (hpar : HasParallelogramLaw R)
    (hmeet : ∀ p q : StarProjection R, ∃ m : StarProjection R, IsGLB {p, q} m)
    {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f) :
    HasOrthogonalProjDecomp e f := by
  let E : StarProjection R := ⟨e, he⟩
  let F : StarProjection R := ⟨f, hf⟩
  obtain ⟨m₁, hm₁⟩ := hmeet E F.compl
  obtain ⟨m₂, hm₂⟩ := hmeet E.compl F
  exact hasOrthogonalProjDecomp_of_isGLB hpar hm₁ hm₂

end MeetRepair

/-! ### 3. Repair 2: Index-$1$ Projections, Rickart $*$-Rings, and Abelian $*$-Rings -/

section IndexOneAndRickartRepair
variable {R : Type*} [Ring R] [StarRing R]

/-- If $e' = \mathrm{LP}(e f)$ and $f' = \mathrm{RP}(e f)$ exist at exponent $n = 1$ in a unital
$*$-ring satisfying `HasParallelogramLaw`, then $(e', e - e', f', f - f')$ is an orthogonal
$*$-projection decomposition of $(e, f)$. -/
theorem isOrthogonalProjDecomp_of_isLeftProj_isRightProj (hpar : HasParallelogramLaw R)
    {e f e' f' : R} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hl : IsLeftProj (e * f) e') (hr : IsRightProj (e * f) f') :
    IsOrthogonalProjDecomp e f e' (e - e') f' (f - f') := by
  obtain ⟨he', hl_mul, hl_ann⟩ := isLeftProj_iff.mp hl
  obtain ⟨hf', hr_mul, hr_ann⟩ := isRightProj_iff.mp hr
  have he'_le : (⟨e', he'⟩ : StarProjection R) ≤ ⟨e, he⟩ :=
    hl.le_of_mul_ppow_eq he le_rfl (by
      simpa only [Semigroup.ppow_one, ← mul_assoc] using
        congrArg (· * f) he.isIdempotentElem.eq)
  have hf'_le : (⟨f', hf'⟩ : StarProjection R) ≤ ⟨f, hf⟩ :=
    hr.le_of_ppow_mul_eq hf le_rfl (by
      simpa only [Semigroup.ppow_one, mul_assoc] using
        congrArg (e * ·) hf.isIdempotentElem.eq)
  have he'e : e' = e' * e := StarProjection.le_def.mp he'_le
  have hee' : e' = e * e' := StarProjection.le_iff_mul_left.mp he'_le
  have hf'f : f' = f' * f := StarProjection.le_def.mp hf'_le
  have hff' : f' = f * f' := StarProjection.le_iff_mul_left.mp hf'_le
  have he''_proj : IsStarProjection (e - e') := StarProjection.sub_isStarProjection_of_le he'_le
  have hf''_proj : IsStarProjection (f - f') := StarProjection.sub_isStarProjection_of_le hf'_le
  have he_orth : e' * (e - e') = 0 := by
    rw [mul_sub, ← he'e, he'.isIdempotentElem.eq, sub_self]
  have hf_orth : f' * (f - f') = 0 := by
    rw [mul_sub, ← hf'f, hf'.isIdempotentElem.eq, sub_self]
  have he'f'_eq : e' * f' = e * f := by
    calc e' * f' = (e' * e) * (f * f') := by rw [← he'e, ← hff']
      _ = e' * ((e * f) * f') := by simp only [mul_assoc]
      _ = e * f := by rw [hr_mul, hl_mul]
  let E' : StarProjection R := ⟨e', he'⟩
  let F' : StarProjection R := ⟨f', hf'⟩
  have hglb : IsGLB {E', F'.compl} ⊥ := by
    refine ⟨by simp, fun k hk ↦ ?_⟩
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def, StarProjection.coe_compl] at hk
    have hkf' : (k : R) * f' = 0 := by
      calc (k : R) * f' = ((k : R) * (1 - f')) * f' := by rw [← hk.2]
        _ = (k : R) * ((1 - f') * f') := mul_assoc _ _ _
        _ = 0 := by rw [sub_mul, one_mul, hf'.isIdempotentElem.eq, sub_self, mul_zero]
    have hk_ef : (k : R) * (e * f) = 0 := by
      rw [← he'f'_eq, ← mul_assoc, ← hk.1, hkf']
    have hke' : (k : R) * e' = 0 := hl_ann (k : R) hk_ef
    have hk0 : (k : R) = 0 := hk.1.trans hke'
    exact (StarProjection.le_def.mpr (by rw [hk0, StarProjection.coe_bot, mul_zero]))
  have hlub : IsLUB {E', F'.compl} ⊤ := by
    refine ⟨by simp, fun k hk ↦ ?_⟩
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hk
    have hkc_e' : k.compl ≤ E'.compl := StarProjection.compl_le_compl_iff.mpr hk.1
    have hkc_f' : k.compl ≤ F' := by
      simpa only [StarProjection.compl_compl] using StarProjection.compl_le_compl_iff.mpr hk.2
    have he'_kc : e' * (k.compl : R) = 0 := by
      have h := StarProjection.le_iff_mul_left.mp hkc_e'
      rw [StarProjection.coe_compl (e := E'), sub_mul, one_mul] at h
      exact sub_eq_self.mp h.symm
    have hef_kc : (e * f) * (k.compl : R) = 0 := by
      rw [← he'f'_eq, mul_assoc, ← StarProjection.le_iff_mul_left.mp hkc_f', he'_kc]
    have hf'_kc : f' * (k.compl : R) = 0 := hr_ann (k.compl : R) hef_kc
    have hkc0 : (k.compl : R) = 0 := (StarProjection.le_iff_mul_left.mp hkc_f').trans hf'_kc
    have hk1 : (k : R) = 1 := by
      rw [StarProjection.coe_compl, sub_eq_zero] at hkc0; exact hkc0.symm
    exact StarProjection.le_def.mpr (by rw [StarProjection.coe_top, hk1, mul_one])
  have heq : ProjEquiv e' f' := by
    have hraw := (hasParallelogramLaw_def R).mp hpar E' F'.compl ⊥ ⊤ hglb hlub
    simpa only [StarProjection.coe_bot, StarProjection.coe_top, StarProjection.coe_compl,
      sub_zero, sub_sub_cancel] using hraw
  have hef'' : e * (f - f') = 0 := by
    have h1 : (e * f) * (f - f') = 0 := by
      rw [mul_sub, mul_assoc, hf.isIdempotentElem.eq, hr_mul, sub_self]
    have h2 : f * (f - f') = f - f' := by
      rw [mul_sub, hf.isIdempotentElem.eq, ← hff']
    rwa [mul_assoc, h2] at h1
  have hfe'' : f * (e - e') = 0 := by
    have h1 : (e - e') * (e * f) = 0 := by
      rw [sub_mul, ← mul_assoc, he.isIdempotentElem.eq, hl_mul, sub_self]
    have h2 : (e - e') * e = e - e' := by
      rw [sub_mul, he.isIdempotentElem.eq, ← he'e]
    rw [← mul_assoc, h2] at h1
    exact mul_comm_zero_of_isStarProjection he''_proj hf h1
  exact ⟨he', he''_proj, he_orth, (add_sub_cancel e' e).symm,
    hf', hf''_proj, hf_orth, (add_sub_cancel f' f).symm, heq, hef'', hfe''⟩

/-- Existential form of `isOrthogonalProjDecomp_of_isLeftProj_isRightProj`. -/
theorem hasOrthogonalProjDecomp_of_isLeftProj_isRightProj (hpar : HasParallelogramLaw R)
    {e f e' f' : R} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hl : IsLeftProj (e * f) e') (hr : IsRightProj (e * f) f') :
    HasOrthogonalProjDecomp e f :=
  ⟨e', e - e', f', f - f', isOrthogonalProjDecomp_of_isLeftProj_isRightProj hpar he hf hl hr⟩

/-- If $r(x) = g R$ for a $*$-projection $g$ in a unital $*$-ring $R$, then $1 - g$ is the right
projection $\mathrm{RP}(x)$. -/
private theorem isRightProj_one_sub_of_rightAnnElem_eq {x g : R} (hg : IsStarProjection g)
    (hEq : rightAnnElem x = Set.range (g * ·)) : IsRightProj x (1 - g) := by
  have hxg : x * g = 0 := by
    have hg_mem : g ∈ rightAnnElem x := hEq.symm ▸ ⟨1, mul_one g⟩
    exact mem_rightAnnElem_iff.mp hg_mem
  refine isRightProj_iff.mpr ⟨hg.one_sub, by rw [mul_sub, mul_one, hxg, sub_zero], fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Set.range (g * ·) := hEq ▸ mem_rightAnnElem_iff.mpr hy
  obtain ⟨z, rfl⟩ := hy_mem
  rw [← mul_assoc, sub_mul, one_mul, hg.isIdempotentElem.eq, sub_self, zero_mul]

/-- In a unital generalized Rickart $*$-ring satisfying `HasParallelogramLaw`, any pair of
$*$-projections $e, f$ whose product $e f$ has stabilized right and left annihilators at exponent
$1$ admits an orthogonal decomposition. -/
theorem IsGenRickartStarRing.hasOrthogonalProjDecomp_of_stabilized [IsGenRickartStarRing R]
    (hpar : HasParallelogramLaw R) {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hr_stab : ∀ n : ℕ+, rightAnnElem (Semigroup.ppow (e * f) n) ⊆ rightAnnElem (e * f))
    (hl_stab : ∀ n : ℕ+, leftAnnElem (Semigroup.ppow (e * f) n) ⊆ leftAnnElem (e * f)) :
    HasOrthogonalProjDecomp e f := by
  obtain ⟨nr, gr, hgr, hEq_r⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq (e * f)
  have hEq_r1 : rightAnnElem (e * f) = Set.range (gr * ·) := by
    have hsub₁ : rightAnnElem (e * f) ⊆ rightAnnElem (Semigroup.ppow (e * f) nr) := by
      simpa only [Semigroup.ppow_one] using rightAnnElem_ppow_mono one_le
    exact (le_antisymm hsub₁ (hr_stab nr)).trans hEq_r
  have hr : IsRightProj (e * f) (1 - gr) := isRightProj_one_sub_of_rightAnnElem_eq hgr hEq_r1
  obtain ⟨nl, gl, hgl, hEq_l⟩ := IsGenRickartStarRing.exists_ppow_rightAnnElem_eq (star (e * f))
  have hEq_l1 : rightAnnElem (star (e * f)) = Set.range (gl * ·) := by
    have hsub₁ : rightAnnElem (star (e * f)) ⊆ rightAnnElem (Semigroup.ppow (star (e * f)) nl) := by
      simpa only [Semigroup.ppow_one] using rightAnnElem_ppow_mono one_le
    have hsub₂ : rightAnnElem (Semigroup.ppow (star (e * f)) nl) ⊆ rightAnnElem (star (e * f)) := by
      intro y hy
      rw [mem_rightAnnElem_iff, ppow_star] at hy
      have hsy : star y ∈ leftAnnElem (Semigroup.ppow (e * f) nl) := by
        rw [mem_leftAnnElem_iff]
        simpa only [star_mul, star_star, star_zero] using congrArg star hy
      have hsy1 := mem_leftAnnElem_iff.mp (hl_stab nl hsy)
      rw [mem_rightAnnElem_iff]
      simpa only [star_mul, star_star, star_zero] using congrArg star hsy1
    exact (le_antisymm hsub₁ hsub₂).trans hEq_l
  have hl : IsLeftProj (e * f) (1 - gl) :=
    isLeftProj_iff_isRightProj_star.mpr (isRightProj_one_sub_of_rightAnnElem_eq hgl hEq_l1)
  exact hasOrthogonalProjDecomp_of_isLeftProj_isRightProj hpar he hf hl hr

/-- Every element in a unital Rickart $*$-ring possesses a right projection $\mathrm{RP}(x)$ and a
left projection $\mathrm{LP}(x)$. -/
private theorem exists_isLeftProj_of_isRickartStarRing [IsRickartStarRing R] (x : R) :
    ∃ l : R, IsLeftProj x l := by
  obtain ⟨g, hg, hEq⟩ := IsRickartStarRing.exists_rightAnnElem_eq (star x)
  exact ⟨1 - g, isLeftProj_iff_isRightProj_star.mpr (isRightProj_one_sub_of_rightAnnElem_eq hg hEq)⟩

/-- In any unital Rickart $*$-ring, every pair of bundled $*$-projections $p, q$ admits a greatest
lower bound $p \wedge q = p - \mathrm{LP}(p (1 - q))$ in `StarProjection R`. -/
theorem IsRickartStarRing.exists_isGLB [IsRickartStarRing R] (p q : StarProjection R) :
    ∃ m : StarProjection R, IsGLB {p, q} m := by
  obtain ⟨l, hl⟩ := exists_isLeftProj_of_isRickartStarRing ((p : R) * (1 - (q : R)))
  obtain ⟨hl_proj, hl_mul, hl_ann⟩ := isLeftProj_iff.mp hl
  have h1p_ann : (1 - (p : R)) * ((p : R) * (1 - (q : R))) = 0 := by
    rw [← mul_assoc, sub_mul, one_mul, p.mul_self, sub_self, zero_mul]
  have h1p_l : (1 - (p : R)) * l = 0 := hl_ann (1 - (p : R)) h1p_ann
  have hlp : (⟨l, hl_proj⟩ : StarProjection R) ≤ p := by
    rw [StarProjection.le_iff_mul_left]
    rw [sub_mul, one_mul, sub_eq_zero] at h1p_l
    exact h1p_l
  refine ⟨StarProjection.subOfLE hlp, ⟨?_, fun k hk ↦ ?_⟩⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def, StarProjection.coe_subOfLE]
    refine ⟨by rw [sub_mul, p.mul_self, ← StarProjection.le_def.mp hlp], ?_⟩
    have hl_1q : l * (1 - (q : R)) = (p : R) * (1 - (q : R)) := by
      calc l * (1 - (q : R)) = (l * (p : R)) * (1 - (q : R)) := by
            rw [← StarProjection.le_def.mp hlp]
        _ = l * ((p : R) * (1 - (q : R))) := mul_assoc _ _ _
        _ = (p : R) * (1 - (q : R)) := hl_mul
    have hsub_1q : ((p : R) - l) * (1 - (q : R)) = 0 := by
      rw [sub_mul, hl_1q, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at hsub_1q
    exact hsub_1q
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hk
    rw [StarProjection.le_def, StarProjection.coe_subOfLE, mul_sub, ← hk.1]
    have hk_p1q : (k : R) * ((p : R) * (1 - (q : R))) = 0 := by
      rw [← mul_assoc, ← hk.1, mul_sub, mul_one, ← hk.2, sub_self]
    rw [hl_ann (k : R) hk_p1q, sub_zero]

/-- Sharp repaired orthogonal decomposition theorem for Rickart $*$-rings: in any unital Rickart
$*$-ring satisfying `HasParallelogramLaw`, every pair of $*$-projections $e, f$ admits an
orthogonal decomposition. -/
theorem IsRickartStarRing.hasOrthogonalProjDecomp [IsRickartStarRing R]
    (hpar : HasParallelogramLaw R) {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f) :
    HasOrthogonalProjDecomp e f :=
  hasOrthogonalProjDecomp_of_forall_exists_isGLB hpar IsRickartStarRing.exists_isGLB he hf

/-- In any reduced unital generalized Rickart $*$-ring satisfying `HasParallelogramLaw`, every pair
of $*$-projections $e, f$ admits an orthogonal decomposition. -/
theorem IsGenRickartStarRing.hasOrthogonalProjDecomp_of_isReduced [IsReduced R]
    [IsGenRickartStarRing R] (hpar : HasParallelogramLaw R) {e f : R}
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    HasOrthogonalProjDecomp e f := by
  let _ : IsRickartStarRing R := IsGenRickartStarRing.isRickartStarRing_of_isReduced
  exact IsRickartStarRing.hasOrthogonalProjDecomp hpar he hf

/-- In any abelian unital $*$-ring (`Ring.IsIdempotentCentral`), every pair of $*$-projections
$e, f$ admits the explicit orthogonal decomposition $e' = f' = e f$, $e'' = e (1 - f)$,
$f'' = f (1 - e)$ (and `HasParallelogramLaw R` holds automatically). -/
theorem isOrthogonalProjDecomp_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f) :
    IsOrthogonalProjDecomp e f (e * f) (e * (1 - f)) (e * f) (f * (1 - e)) := by
  have hcomm_ef : Commute e f :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem he.isIdempotentElem f
  have hcomm_e1f : Commute e (1 - f) :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem he.isIdempotentElem (1 - f)
  have hcomm_f1e : Commute f (1 - e) :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem hf.isIdempotentElem (1 - e)
  have hef_proj : IsStarProjection (e * f) := he.mul hf hcomm_ef
  have he''_proj : IsStarProjection (e * (1 - f)) := he.mul hf.one_sub hcomm_e1f
  have hf''_proj : IsStarProjection (f * (1 - e)) := hf.mul he.one_sub hcomm_f1e
  have he_orth : (e * f) * (e * (1 - f)) = 0 := by
    calc (e * f) * (e * (1 - f)) = e * (f * e) * (1 - f) := by simp only [mul_assoc]
      _ = e * (e * f) * (1 - f) := by rw [hcomm_ef.eq]
      _ = (e * e) * (f * (1 - f)) := by simp only [mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hf.isIdempotentElem.eq, sub_self, mul_zero]
  have hf_orth : (e * f) * (f * (1 - e)) = 0 := by
    calc (e * f) * (f * (1 - e)) = e * (f * f) * (1 - e) := by simp only [mul_assoc]
      _ = f * (e * (1 - e)) := by
            rw [hf.isIdempotentElem.eq, hcomm_ef.eq]; simp only [mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, he.isIdempotentElem.eq, sub_self, mul_zero]
  have hef'' : e * (f * (1 - e)) = 0 := by
    calc e * (f * (1 - e)) = (e * f) * (1 - e) := (mul_assoc _ _ _).symm
      _ = f * (e * (1 - e)) := by rw [hcomm_ef.eq, mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, he.isIdempotentElem.eq, sub_self, mul_zero]
  have hfe'' : f * (e * (1 - f)) = 0 := by
    calc f * (e * (1 - f)) = (f * e) * (1 - f) := (mul_assoc _ _ _).symm
      _ = e * (f * (1 - f)) := by rw [← hcomm_ef.eq, mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hf.isIdempotentElem.eq, sub_self, mul_zero]
  exact ⟨hef_proj, he''_proj, he_orth, by rw [mul_sub, mul_one]; abel,
    hef_proj, hf''_proj, hf_orth, by rw [hcomm_ef.eq, mul_sub, mul_one]; abel,
    ProjEquiv.refl hef_proj, hef'', hfe''⟩

/-- Every pair of $*$-projections in an abelian unital $*$-ring (`Ring.IsIdempotentCentral`) admits
an orthogonal decomposition. -/
theorem hasOrthogonalProjDecomp_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f) :
    HasOrthogonalProjDecomp e f :=
  ⟨e * f, e * (1 - f), e * f, f * (1 - e), isOrthogonalProjDecomp_of_isIdempotentCentral he hf⟩

end IndexOneAndRickartRepair

/-! ### 4. Counterexample: Locally Constant Cantor Algebra and Asymmetric Trivial Extension -/

section CantorCounterexample

/-- Locally constant rational-valued functions on the Cantor space $\{0, 1\}^{\mathbb{N}}$
(`(ℕ → Bool) → ℚ`) depending on finitely many coordinates, bundled as a commutative subring. -/
def cylindricalRat : Subring ((ℕ → Bool) → ℚ) where
  carrier := {a : (ℕ → Bool) → ℚ |
    ∃ N : ℕ, ∀ x y : ℕ → Bool, (∀ k < N, x k = y k) → a x = a y}
  mul_mem' := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun x y hxy ↦ ?_⟩
    change a x * b x = a y * b y
    rw [hNa x y fun k hk ↦ hxy k (lt_of_lt_of_le hk (le_max_left _ _)),
      hNb x y fun k hk ↦ hxy k (lt_of_lt_of_le hk (le_max_right _ _))]
  one_mem' := ⟨0, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun x y hxy ↦ ?_⟩
    change a x + b x = a y + b y
    rw [hNa x y fun k hk ↦ hxy k (lt_of_lt_of_le hk (le_max_left _ _)),
      hNb x y fun k hk ↦ hxy k (lt_of_lt_of_le hk (le_max_right _ _))]
  zero_mem' := ⟨0, fun _ _ _ ↦ rfl⟩
  neg_mem' := by
    rintro a ⟨Na, hNa⟩
    exact ⟨Na, fun x y hxy ↦ congrArg Neg.neg (hNa x y hxy)⟩

private theorem cylindricalRat_ext {a b : cylindricalRat} (h : ∀ x : ℕ → Bool, a.1 x = b.1 x) :
    a = b :=
  Subtype.ext (funext h)

@[simp] private theorem cylindricalRat_mul_apply (a b : cylindricalRat) (x : ℕ → Bool) :
    (a * b).1 x = a.1 x * b.1 x := by rfl

@[simp] private theorem cylindricalRat_add_apply (a b : cylindricalRat) (x : ℕ → Bool) :
    (a + b).1 x = a.1 x + b.1 x := by rfl

@[simp] private theorem cylindricalRat_sub_apply (a b : cylindricalRat) (x : ℕ → Bool) :
    (a - b).1 x = a.1 x - b.1 x := by rfl

@[simp] private theorem cylindricalRat_one_apply (x : ℕ → Bool) :
    (1 : cylindricalRat).1 x = 1 := by rfl

@[simp] private theorem cylindricalRat_zero_apply (x : ℕ → Bool) :
    (0 : cylindricalRat).1 x = 0 := by rfl

/-- Support idempotent (`0` where $a(x) = 0$, `1` where $a(x) \neq 0$) of `a : cylindricalRat`. -/
def cylSupp (a : cylindricalRat) : cylindricalRat :=
  ⟨fun x ↦ if a.1 x = 0 then 0 else 1, by
    obtain ⟨N, hN⟩ := a.2
    exact ⟨N, fun x y hxy ↦ by simp only [hN x y hxy]⟩⟩

/-- Definitional unfolding of `cylSupp` at a point $x \in \{0, 1\}^{\mathbb{N}}$. -/
@[simp] theorem cylSupp_apply (a : cylindricalRat) (x : ℕ → Bool) :
    (cylSupp a).1 x = if a.1 x = 0 then 0 else 1 := by rfl

/-- Pointwise von Neumann regular pseudo-inverse $x \mapsto a(x)^{-1}$ on `cylindricalRat`. -/
def cylInv (a : cylindricalRat) : cylindricalRat :=
  ⟨fun x ↦ (a.1 x)⁻¹, by
    obtain ⟨N, hN⟩ := a.2
    exact ⟨N, fun x y hxy ↦ by simp only [hN x y hxy]⟩⟩

/-- Definitional unfolding of `cylInv` at a point $x \in \{0, 1\}^{\mathbb{N}}$. -/
@[simp] theorem cylInv_apply (a : cylindricalRat) (x : ℕ → Bool) :
    (cylInv a).1 x = (a.1 x)⁻¹ := by rfl

private theorem isIdempotentElem_cylSupp (a : cylindricalRat) : IsIdempotentElem (cylSupp a) := by
  refine cylindricalRat_ext fun x ↦ ?_
  simp only [cylindricalRat_mul_apply, cylSupp_apply]; split_ifs <;> ring

private theorem mul_cylSupp (a : cylindricalRat) : a * cylSupp a = a := by
  refine cylindricalRat_ext fun x ↦ ?_
  simp only [cylindricalRat_mul_apply, cylSupp_apply]
  split_ifs with h; · rw [h, mul_zero]
  exact mul_one _

private theorem mul_cylInv (a : cylindricalRat) : a * cylInv a = cylSupp a := by
  refine cylindricalRat_ext fun x ↦ ?_
  simp only [cylindricalRat_mul_apply, cylInv_apply, cylSupp_apply]
  split_ifs with h; · rw [h, zero_mul]
  exact mul_inv_cancel₀ h

private theorem idempotent_apply_eq_zero_or_one {p : cylindricalRat} (hp : IsIdempotentElem p)
    (x : ℕ → Bool) : p.1 x = 0 ∨ p.1 x = 1 := by
  have hmul : p.1 x * p.1 x = p.1 x := congrFun (congrArg Subtype.val hp.eq) x
  rcases mul_eq_zero.mp (show p.1 x * (p.1 x - 1) = 0 by linarith) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private theorem eq_one_of_idem_mul_eq_one {p q : cylindricalRat}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) {x : ℕ → Bool}
    (hx : p.1 x * q.1 x = 1) : p.1 x = 1 ∧ q.1 x = 1 := by
  refine ⟨?_, ?_⟩
  · rcases idempotent_apply_eq_zero_or_one hp x with h | h; · rw [h, zero_mul] at hx; norm_num at hx
    exact h
  · rcases idempotent_apply_eq_zero_or_one hq x with h | h; · rw [h, mul_zero] at hx; norm_num at hx
    exact h

/-- Atomlessness of `cylindricalRat`: every element `p` taking value `1` at `x₀` admits a nonzero
idempotent sub-cylinder `v` (`v ≠ 0`, `v * p = v`) vanishing on any prescribed finite set
`F : Finset (ℕ → Bool)`. -/
theorem exists_disjoint_cylinder {p : cylindricalRat} {x₀ : ℕ → Bool} (hx₀ : p.1 x₀ = 1)
    (F : Finset (ℕ → Bool)) :
    ∃ v : cylindricalRat,
      IsIdempotentElem v ∧ v ≠ 0 ∧ v * p = v ∧ ∀ z ∈ F, v.1 z = 0 := by
  classical
  obtain ⟨N, hN⟩ := p.2
  let φ : ℕ → (ℕ → Bool) := fun m ↦ Function.update x₀ (N + m) (!x₀ (N + m))
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ hm
    by_contra hne
    have hval := congrFun hm (N + m₁)
    have hne_add : N + m₁ ≠ N + m₂ := by omega
    simp only [φ, Function.update_self, Function.update_of_ne hne_add] at hval
    cases x₀ (N + m₁) <;> simp at hval
  let m₀ : ℕ := (F.preimage φ hφ_inj.injOn).sup id + 1
  let x₁ : ℕ → Bool := φ m₀
  have hx₁F : x₁ ∉ F := by
    intro hmem
    have hm₀_mem : m₀ ∈ F.preimage φ hφ_inj.injOn := Finset.mem_preimage.mpr hmem
    have hle : m₀ ≤ (F.preimage φ hφ_inj.injOn).sup id := Finset.le_sup (f := id) hm₀_mem
    omega
  have hx₁_agree : ∀ k < N, x₁ k = x₀ k := fun k hk ↦
    Function.update_of_ne (by omega) _ _
  have hx₁p : p.1 x₁ = 1 := (hN x₁ x₀ hx₁_agree).trans hx₀
  let sepIdx : ∀ z : ℕ → Bool, z ≠ x₁ → ℕ :=
    fun z hz ↦ Classical.choose (Function.ne_iff.mp hz)
  have sepIdx_spec : ∀ (z : ℕ → Bool) (hz : z ≠ x₁), z (sepIdx z hz) ≠ x₁ (sepIdx z hz) :=
    fun z hz ↦ Classical.choose_spec (Function.ne_iff.mp hz)
  let M : ℕ := max N (F.attach.sup fun z ↦ sepIdx z.1 (fun h ↦ hx₁F (h ▸ z.2)) + 1)
  let v : cylindricalRat :=
    ⟨fun y ↦ if ∀ k ∈ Finset.range M, y k = x₁ k then 1 else 0,
      ⟨M, fun x y hxy ↦ by
        simp only [Finset.mem_range]
        congr 1
        exact propext ⟨fun hx k hk ↦ (hxy k hk).symm.trans (hx k hk),
          fun hy k hk ↦ (hxy k hk).trans (hy k hk)⟩⟩⟩
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · refine cylindricalRat_ext fun y ↦ ?_
    change v.1 y * v.1 y = v.1 y
    simp only [v]; split_ifs <;> ring
  · intro hv0
    have hvx₁ : v.1 x₁ = 0 := congrFun (congrArg Subtype.val hv0) x₁
    have hvx₁_one : v.1 x₁ = 1 := by simp [v]
    linarith
  · refine cylindricalRat_ext fun y ↦ ?_
    change v.1 y * p.1 y = v.1 y
    simp only [v]
    split_ifs with hy
    · have hpy : p.1 y = 1 :=
        (hN y x₁ fun k hk ↦
          hy k (Finset.mem_range.mpr (lt_of_lt_of_le hk (le_max_left _ _)))).trans hx₁p
      rw [hpy, mul_one]
    · exact zero_mul _
  · intro z hz
    have hzx₁ : z ≠ x₁ := fun h ↦ hx₁F (h ▸ hz)
    let k := sepIdx z hzx₁
    have hk_le : k + 1 ≤ F.attach.sup fun w ↦ sepIdx w.1 (fun h ↦ hx₁F (h ▸ w.2)) + 1 :=
      Finset.le_sup (f := fun w : {w // w ∈ F} ↦ sepIdx w.1 (fun h ↦ hx₁F (h ▸ w.2)) + 1)
        (Finset.mem_attach F ⟨z, hz⟩)
    have hk_lt : k < M := lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_trans hk_le (le_max_right N _))
    have hnot : ¬ ∀ j ∈ Finset.range M, z j = x₁ j := fun hall ↦
      sepIdx_spec z hzx₁ (hall k (Finset.mem_range.mpr hk_lt))
    simp only [v, ite_eq_right_iff]
    exact fun hall ↦ (hnot hall).elim

/-- Finitely supported rational kernels on $\{0, 1\}^{\mathbb{N}} \times \{0, 1\}^{\mathbb{N}}$,
carrying the asymmetric `(cylindricalRat, cylindricalRat)`-bimodule actions
$(a \cdot m)(x, y) = a(x) m(x, y)$ and $(m \cdot a)(x, y) = m(x, y) a(y)$. -/
@[ext]
structure CantorKernel where
  /-- Underlying finitely supported function `((ℕ → Bool) × (ℕ → Bool)) →₀ ℚ`. -/
  toFinsupp : ((ℕ → Bool) × (ℕ → Bool)) →₀ ℚ

/-- Function-like coercion evaluating a `CantorKernel` on pairs `(x, y)`. -/
instance instFunLikeCantorKernel : FunLike CantorKernel ((ℕ → Bool) × (ℕ → Bool)) ℚ :=
  ⟨fun m ij ↦ m.toFinsupp ij,
    fun _ _ h ↦ CantorKernel.ext (DFunLike.ext _ _ fun ij ↦ congrFun h ij)⟩

@[simp] private theorem cantorKernel_mk_apply (f : ((ℕ → Bool) × (ℕ → Bool)) →₀ ℚ)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : (⟨f⟩ : CantorKernel) ij = f ij := by rfl

@[simp] private theorem cantorKernel_toFinsupp_apply (m : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : m.toFinsupp ij = m ij := by rfl

private theorem cantorKernel_ext {m₁ m₂ : CantorKernel}
    (h : ∀ x y : ℕ → Bool, m₁ (x, y) = m₂ (x, y)) : m₁ = m₂ :=
  DFunLike.ext _ _ fun ⟨x, y⟩ ↦ h x y

/-- Constructor for `CantorKernel` from a function supported inside a prescribed `Finset`. -/
noncomputable def CantorKernel.ofFinset (s : Finset ((ℕ → Bool) × (ℕ → Bool)))
    (f : (ℕ → Bool) × (ℕ → Bool) → ℚ)
    (hf : ∀ x y : ℕ → Bool, f (x, y) ≠ 0 → (x, y) ∈ s) : CantorKernel :=
  ⟨Finsupp.onFinset s f fun ⟨x, y⟩ h ↦ hf x y h⟩

@[simp] private theorem cantorKernel_ofFinset_apply (s : Finset ((ℕ → Bool) × (ℕ → Bool)))
    (f : (ℕ → Bool) × (ℕ → Bool) → ℚ)
    (hf : ∀ x y : ℕ → Bool, f (x, y) ≠ 0 → (x, y) ∈ s) (ij : (ℕ → Bool) × (ℕ → Bool)) :
    CantorKernel.ofFinset s f hf ij = f ij := by
  simp [CantorKernel.ofFinset]

/-- Additive commutative group structure on `CantorKernel`. -/
noncomputable instance instAddCommGroupCantorKernel : AddCommGroup CantorKernel where
  zero := ⟨0⟩
  add m₁ m₂ := ⟨m₁.1 + m₂.1⟩
  neg m := ⟨-m.1⟩
  sub m₁ m₂ := ⟨m₁.1 - m₂.1⟩
  nsmul n m := ⟨n • m.1⟩
  zsmul z m := ⟨z • m.1⟩
  add_assoc _ _ _ := by exact CantorKernel.ext (add_assoc _ _ _)
  zero_add _ := by exact CantorKernel.ext (zero_add _)
  add_zero _ := by exact CantorKernel.ext (add_zero _)
  neg_add_cancel _ := by exact CantorKernel.ext (neg_add_cancel _)
  add_comm _ _ := by exact CantorKernel.ext (add_comm _ _)
  sub_eq_add_neg _ _ := by exact CantorKernel.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := by exact CantorKernel.ext (zero_smul _ _)
  nsmul_succ n m := by exact CantorKernel.ext (succ_nsmul m.1 n)
  zsmul_zero' _ := by exact CantorKernel.ext (zero_smul _ _)
  zsmul_succ' n m := by exact CantorKernel.ext (SubNegMonoid.zsmul_succ' n m.1)
  zsmul_neg' n m := by exact CantorKernel.ext (SubNegMonoid.zsmul_neg' n m.1)

@[simp] private theorem cantorKernel_zero_apply (ij : (ℕ → Bool) × (ℕ → Bool)) :
    (0 : CantorKernel) ij = 0 := by rfl

@[simp] private theorem cantorKernel_add_apply (m₁ m₂ : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : (m₁ + m₂) ij = m₁ ij + m₂ ij := by
  exact Finsupp.add_apply m₁.1 m₂.1 ij

@[simp] private theorem cantorKernel_neg_apply (m : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : (-m) ij = -m ij := by
  exact Finsupp.neg_apply m.1 ij

@[simp] private theorem cantorKernel_sub_apply (m₁ m₂ : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : (m₁ - m₂) ij = m₁ ij - m₂ ij := by
  exact Finsupp.sub_apply m₁.1 m₂.1 ij

/-- Left scalar action `(a • m)(x, y) = a(x) m(x, y)` on `CantorKernel`. -/
noncomputable instance instSMulLeftCantorKernel : SMul cylindricalRat CantorKernel where
  smul a m := CantorKernel.ofFinset m.1.support (fun ij ↦ a.1 ij.1 * m ij)
    fun x y h ↦ by
      rw [Finsupp.mem_support_iff, cantorKernel_toFinsupp_apply]
      exact right_ne_zero_of_mul h

@[simp] private theorem cantorKernel_smul_left_apply (a : cylindricalRat) (m : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : (a • m) ij = a.1 ij.1 * m ij := by
  simp [HSMul.hSMul, SMul.smul]

/-- Left `cylindricalRat`-module structure on `CantorKernel`. -/
noncomputable instance instModuleLeftCantorKernel : Module cylindricalRat CantorKernel where
  one_smul _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp
  mul_smul _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [mul_assoc]
  smul_zero _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp
  smul_add _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [mul_add]
  add_smul _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [add_mul]
  zero_smul _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp

/-- Right scalar action `(MulOpposite.op a • m)(x, y) = m(x, y) a(y)` on `CantorKernel`. -/
noncomputable instance instSMulRightCantorKernel : SMul cylindricalRatᵐᵒᵖ CantorKernel where
  smul a m := CantorKernel.ofFinset m.1.support (fun ij ↦ m ij * (MulOpposite.unop a).1 ij.2)
    fun x y h ↦ by
      rw [Finsupp.mem_support_iff, cantorKernel_toFinsupp_apply]
      exact left_ne_zero_of_mul h

@[simp] private theorem cantorKernel_smul_right_apply (a : cylindricalRatᵐᵒᵖ) (m : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : (a • m) ij = m ij * (MulOpposite.unop a).1 ij.2 := by
  simp [HSMul.hSMul, SMul.smul]

/-- Right `cylindricalRat`-module structure on `CantorKernel`. -/
noncomputable instance instModuleRightCantorKernel : Module cylindricalRatᵐᵒᵖ CantorKernel where
  one_smul _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp
  mul_smul _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [mul_assoc]
  smul_zero _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp
  smul_add _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [add_mul]
  add_smul _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [mul_add]
  zero_smul _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp

/-- Bimodule associativity `(a • (op b • m)) = op b • (a • m)` on `CantorKernel`. -/
instance instSMulCommClassCantorKernel :
    SMulCommClass cylindricalRat cylindricalRatᵐᵒᵖ CantorKernel where
  smul_comm _ _ _ := by refine cantorKernel_ext fun _ _ ↦ ?_; simp [mul_assoc]

/-- Coordinate-transpose operation `(m.swap)(x, y) = m(y, x)` on `CantorKernel`. -/
noncomputable def CantorKernel.swap (m : CantorKernel) : CantorKernel :=
  CantorKernel.ofFinset (m.1.support.map (Equiv.prodComm _ _).toEmbedding)
    (fun ij ↦ m (ij.2, ij.1)) fun x y h ↦ by
      refine Finset.mem_map.mpr ⟨(y, x), ?_, rfl⟩
      rwa [Finsupp.mem_support_iff, cantorKernel_toFinsupp_apply]

@[simp] private theorem cantorKernel_swap_apply (m : CantorKernel)
    (ij : (ℕ → Bool) × (ℕ → Bool)) : m.swap ij = m (ij.2, ij.1) := by
  simp [CantorKernel.swap]

/-- Trivial square-zero extension `cylindricalRat ⊕ CantorKernel`, forming a unital $*$-ring under
`(r, m)^* = (r, m.swap)`. -/
abbrev CantorTrivExt : Type := TrivSqZeroExt cylindricalRat CantorKernel

/-- Explicit pair constructor `(r, m)` for `CantorTrivExt` preserving `CantorTrivExt` typing. -/
def cantorExtMk (r : cylindricalRat) (m : CantorKernel) : CantorTrivExt := (r, m)

@[simp] private theorem fst_cantorExtMk (r : cylindricalRat) (m : CantorKernel) :
    (cantorExtMk r m).fst = r := by rfl

@[simp] private theorem snd_cantorExtMk (r : cylindricalRat) (m : CantorKernel) :
    (cantorExtMk r m).snd = m := by rfl

/-- Involution `(r, m)^* = (r, m.swap)` on `CantorTrivExt`. -/
noncomputable instance instStarCantorTrivExt : Star CantorTrivExt where
  star z := cantorExtMk z.fst z.snd.swap

@[simp] private theorem fst_star_cantorTrivExt (z : CantorTrivExt) :
    (star z).fst = z.fst := by rfl

@[simp] private theorem snd_star_cantorTrivExt_apply (z : CantorTrivExt) (x y : ℕ → Bool) :
    (star z).snd (x, y) = z.snd (y, x) := by
  simp [Star.star]

/-- Unital $*$-ring structure on `CantorTrivExt` given by `(r, m)^* = (r, m.swap)`. -/
noncomputable instance instStarRingCantorTrivExt : StarRing CantorTrivExt where
  star_involutive _ := by
    refine TrivSqZeroExt.ext (by simp) (cantorKernel_ext fun _ _ ↦ ?_)
    simp only [snd_star_cantorTrivExt_apply]
  star_mul z₁ z₂ := by
    refine TrivSqZeroExt.ext (by simp [mul_comm]) (cantorKernel_ext fun x y ↦ ?_)
    simp only [snd_star_cantorTrivExt_apply, TrivSqZeroExt.snd_mul, fst_star_cantorTrivExt,
      cantorKernel_add_apply, cantorKernel_smul_left_apply, cantorKernel_smul_right_apply,
      MulOpposite.unop_op]
    ring
  star_add _ _ := by
    refine TrivSqZeroExt.ext (by simp) (cantorKernel_ext fun _ _ ↦ ?_)
    simp only [snd_star_cantorTrivExt_apply, TrivSqZeroExt.snd_add, cantorKernel_add_apply]

/-- Characterization of $*$-projections in `CantorTrivExt`: $(p, b)$ is a $*$-projection iff $p$ is
idempotent in `cylindricalRat`, $b$ is symmetric, and $b(x, y) = 0$ whenever $p(x) = p(y)$. -/
theorem isStarProjection_cantorTrivExt_iff (P : CantorTrivExt) :
    IsStarProjection P ↔
      IsIdempotentElem P.fst ∧ (∀ x y : ℕ → Bool, P.snd (x, y) = P.snd (y, x)) ∧
        ∀ x y : ℕ → Bool, P.fst.1 x = P.fst.1 y → P.snd (x, y) = 0 := by
  rw [isStarProjection_iff']
  refine ⟨fun ⟨hidem, hstar⟩ ↦ ?_, fun ⟨hp, hsymm, hdiag⟩ ↦ ?_⟩
  · have hp : IsIdempotentElem P.fst := congrArg TrivSqZeroExt.fst hidem
    have hsymm : ∀ x y : ℕ → Bool, P.snd (x, y) = P.snd (y, x) := fun x y ↦ by
      have h := congrArg (fun z : CantorTrivExt ↦ z.snd (y, x)) hstar
      rwa [snd_star_cantorTrivExt_apply] at h
    refine ⟨hp, hsymm, fun x y hxy ↦ ?_⟩
    have hsnd := congrArg (fun z : CantorTrivExt ↦ z.snd (x, y)) hidem
    simp only [TrivSqZeroExt.snd_mul, cantorKernel_add_apply, cantorKernel_smul_left_apply,
      cantorKernel_smul_right_apply, MulOpposite.unop_op] at hsnd
    rcases idempotent_apply_eq_zero_or_one hp x with hx | hx <;> (rw [← hxy, hx] at hsnd; linarith)
  · refine ⟨TrivSqZeroExt.ext hp.eq (cantorKernel_ext fun x y ↦ ?_),
      TrivSqZeroExt.ext (by simp)
        (cantorKernel_ext fun x y ↦ by rw [snd_star_cantorTrivExt_apply, hsymm y x])⟩
    simp only [TrivSqZeroExt.snd_mul, cantorKernel_add_apply, cantorKernel_smul_left_apply,
      cantorKernel_smul_right_apply, MulOpposite.unop_op]
    rcases idempotent_apply_eq_zero_or_one hp x with hx | hx <;>
      rcases idempotent_apply_eq_zero_or_one hp y with hy | hy
    · rw [hdiag x y (hx.trans hy.symm)]; ring
    · rw [hx, hy]; ring
    · rw [hx, hy]; ring
    · rw [hdiag x y (hx.trans hy.symm)]; ring

/-- Characterization of the projection partial order $P \le Q$ in `StarProjection CantorTrivExt`. -/
theorem le_cantorTrivExt_iff {P Q : StarProjection CantorTrivExt} :
    P ≤ Q ↔
      (∀ x : ℕ → Bool, (P : CantorTrivExt).fst.1 x = 1 → (Q : CantorTrivExt).fst.1 x = 1) ∧
        ∀ x y : ℕ → Bool, (P : CantorTrivExt).fst.1 x = 1 → (Q : CantorTrivExt).fst.1 y = 0 →
          (P : CantorTrivExt).snd (x, y) = (Q : CantorTrivExt).snd (x, y) := by
  obtain ⟨hp, _, hPdiag⟩ :=
    (isStarProjection_cantorTrivExt_iff (P : CantorTrivExt)).mp P.isStarProjection
  obtain ⟨hq, _, hQdiag⟩ :=
    (isStarProjection_cantorTrivExt_iff (Q : CantorTrivExt)).mp Q.isStarProjection
  rw [StarProjection.le_def]
  refine ⟨fun hEq ↦ ?_, fun ⟨hfst, hsnd⟩ ↦ ?_⟩
  · have h1 := congrArg TrivSqZeroExt.fst hEq
    refine ⟨fun x hx ↦ ?_, fun x y hx hy ↦ ?_⟩
    · have hval : (P : CantorTrivExt).fst.1 x =
          (P : CantorTrivExt).fst.1 x * (Q : CantorTrivExt).fst.1 x :=
        congrFun (congrArg Subtype.val h1) x
      rw [hx, one_mul] at hval; exact hval.symm
    · have h2 := congrArg (fun z : CantorTrivExt ↦ z.snd (x, y)) hEq
      simp only [TrivSqZeroExt.snd_mul, cantorKernel_add_apply, cantorKernel_smul_left_apply,
        cantorKernel_smul_right_apply, MulOpposite.unop_op, hx, hy] at h2
      linarith
  · refine TrivSqZeroExt.ext (cylindricalRat_ext fun x ↦ ?_) (cantorKernel_ext fun x y ↦ ?_)
    · change (P : CantorTrivExt).fst.1 x =
        (P : CantorTrivExt).fst.1 x * (Q : CantorTrivExt).fst.1 x
      rcases idempotent_apply_eq_zero_or_one hp x with hx | hx
      · rw [hx, zero_mul]
      · rw [hx, hfst x hx, one_mul]
    · simp only [TrivSqZeroExt.snd_mul, cantorKernel_add_apply, cantorKernel_smul_left_apply,
        cantorKernel_smul_right_apply, MulOpposite.unop_op]
      rcases idempotent_apply_eq_zero_or_one hp x with hx | hx <;>
        rcases idempotent_apply_eq_zero_or_one hq y with hy | hy
      · have hpy : (P : CantorTrivExt).fst.1 y = 0 := by
          rcases idempotent_apply_eq_zero_or_one hp y with hpy | hpy
          · exact hpy
          · exact absurd (hfst y hpy) (by rw [hy]; norm_num)
        rw [hPdiag x y (hx.trans hpy.symm), hx, hy]; ring
      · rw [hx, hy]; ring
      · rw [hx, hy, hsnd x y hx hy]; ring
      · rw [hQdiag x y ((hfst x hx).trans hy.symm), hx, hy]; ring

/-- `CantorTrivExt` is a generalized Rickart $*$-ring (with exponent $n = 2$ for every element). -/
instance instIsGenRickartStarRingCantorTrivExt : IsGenRickartStarRing CantorTrivExt where
  exists_ppow_rightAnnElem_eq z := by
    classical
    let s := cylSupp z.fst
    let u := cylInv z.fst
    let b : CantorKernel :=
      CantorKernel.ofFinset (z.snd.1.support ∪ z.snd.swap.1.support)
        (fun ij ↦
          if s.1 ij.1 = 1 ∧ s.1 ij.2 = 0 then u.1 ij.1 * z.snd ij
          else if s.1 ij.1 = 0 ∧ s.1 ij.2 = 1 then u.1 ij.2 * z.snd (ij.2, ij.1)
          else 0)
        fun x y hne ↦ by
          rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
            cantorKernel_toFinsupp_apply, cantorKernel_toFinsupp_apply, cantorKernel_swap_apply]
          split_ifs at hne
          · exact Or.inl (right_ne_zero_of_mul hne)
          · exact Or.inr (right_ne_zero_of_mul hne)
          · exact (hne rfl).elim
    let g : CantorTrivExt := cantorExtMk (1 - s) (-b)
    have hs : IsIdempotentElem s := isIdempotentElem_cylSupp z.fst
    have hg_proj : IsStarProjection g := by
      rw [isStarProjection_cantorTrivExt_iff]
      refine ⟨by simpa only [g, fst_cantorExtMk] using hs.one_sub,
        fun x y ↦ ?_, fun x y h1s_eq ↦ ?_⟩
      · simp only [g, snd_cantorExtMk, cantorKernel_neg_apply, b, cantorKernel_ofFinset_apply]
        rcases idempotent_apply_eq_zero_or_one hs x with hx | hx <;>
          rcases idempotent_apply_eq_zero_or_one hs y with hy | hy <;>
          norm_num [hx, hy]
      · simp only [g, fst_cantorExtMk, cylindricalRat_sub_apply, cylindricalRat_one_apply] at h1s_eq
        have hs_eq : s.1 x = s.1 y := by linarith
        simp only [g, snd_cantorExtMk, cantorKernel_neg_apply, b, cantorKernel_ofFinset_apply,
          hs_eq]
        rcases idempotent_apply_eq_zero_or_one hs y with hy | hy <;> norm_num [hy]
    have hppow2 : Semigroup.ppow z 2 = z * z := rfl
    have hz2_g : (z * z) * g = 0 := by
      refine TrivSqZeroExt.ext (cylindricalRat_ext fun x ↦ ?_) (cantorKernel_ext fun x y ↦ ?_)
      · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, g, fst_cantorExtMk,
          cylindricalRat_mul_apply, cylindricalRat_sub_apply, cylindricalRat_one_apply,
          cylindricalRat_zero_apply]
        have hms : z.fst.1 x * s.1 x = z.fst.1 x :=
          congrFun (congrArg Subtype.val (mul_cylSupp z.fst)) x
        calc (z.fst.1 x * z.fst.1 x) * (1 - s.1 x) =
              z.fst.1 x * (z.fst.1 x - z.fst.1 x * s.1 x) := by ring
          _ = 0 := by rw [hms, sub_self, mul_zero]
      · simp only [g, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, fst_cantorExtMk,
          snd_cantorExtMk, cantorKernel_add_apply, cantorKernel_smul_left_apply,
          cantorKernel_smul_right_apply, MulOpposite.unop_op, cantorKernel_neg_apply,
          TrivSqZeroExt.snd_zero, cantorKernel_zero_apply, cylindricalRat_mul_apply,
          cylindricalRat_sub_apply, cylindricalRat_one_apply, b, cantorKernel_ofFinset_apply]
        have hzx_zero : s.1 x = 0 → z.fst.1 x = 0 := fun hx0 ↦ by
          have h := congrFun (congrArg Subtype.val (mul_cylSupp z.fst)) x
          change z.fst.1 x * s.1 x = z.fst.1 x at h; rw [hx0, mul_zero] at h; exact h.symm
        have hzy_zero : s.1 y = 0 → z.fst.1 y = 0 := fun hy0 ↦ by
          have h := congrFun (congrArg Subtype.val (mul_cylSupp z.fst)) y
          change z.fst.1 y * s.1 y = z.fst.1 y at h; rw [hy0, mul_zero] at h; exact h.symm
        have hzu_x : z.fst.1 x * u.1 x = s.1 x :=
          congrFun (congrArg Subtype.val (mul_cylInv z.fst)) x
        rcases idempotent_apply_eq_zero_or_one hs x with hx | hx <;>
          rcases idempotent_apply_eq_zero_or_one hs y with hy | hy
        · norm_num [hx, hy, hzx_zero hx, hzy_zero hy]
        · norm_num [hx, hy, hzx_zero hx]
        · simp only [hx, hy, and_self, ite_true, hzy_zero hy]
          calc (z.fst.1 x * z.fst.1 x) * -(u.1 x * z.snd (x, y)) +
                (z.fst.1 x * z.snd (x, y) + z.snd (x, y) * 0) * (1 - 0)
              = -(z.fst.1 x * (z.fst.1 x * u.1 x) * z.snd (x, y)) +
                  z.fst.1 x * z.snd (x, y) := by ring
            _ = 0 := by rw [hzu_x, hx]; ring
        · norm_num [hx, hy]
    refine ⟨2, g, hg_proj, ?_⟩
    rw [hppow2]
    ext w
    rw [mem_rightAnnElem_iff, Set.mem_range]
    refine ⟨fun hw ↦ ⟨w, ?_⟩, by rintro ⟨t, rfl⟩; rw [← mul_assoc, hz2_g, zero_mul]⟩
    have hw_fst := congrArg TrivSqZeroExt.fst hw
    have hsr : ∀ y : ℕ → Bool, s.1 y = 1 → w.fst.1 y = 0 := fun y hy ↦ by
      have hy_mul : (z.fst.1 y * z.fst.1 y) * w.fst.1 y = 0 :=
        congrFun (congrArg Subtype.val hw_fst) y
      have hzy_ne : z.fst.1 y ≠ 0 := by intro h0; simp [s, h0] at hy
      rcases mul_eq_zero.mp hy_mul with hzz | hwy
      · exact absurd (mul_self_eq_zero.mp hzz) hzy_ne
      · exact hwy
    refine TrivSqZeroExt.ext (cylindricalRat_ext fun x ↦ ?_) (cantorKernel_ext fun x y ↦ ?_)
    · simp only [TrivSqZeroExt.fst_mul, g, fst_cantorExtMk, cylindricalRat_mul_apply,
        cylindricalRat_sub_apply, cylindricalRat_one_apply]
      rcases idempotent_apply_eq_zero_or_one hs x with hx | hx
      · rw [hx]; ring
      · rw [hx, hsr x hx]; ring
    · have hw_snd := congrArg (fun t : CantorTrivExt ↦ t.snd (x, y)) hw
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_zero,
        cantorKernel_add_apply, cantorKernel_smul_left_apply, cantorKernel_smul_right_apply,
        MulOpposite.unop_op, cantorKernel_zero_apply, cylindricalRat_mul_apply] at hw_snd
      simp only [g, TrivSqZeroExt.snd_mul, fst_cantorExtMk, snd_cantorExtMk,
        cantorKernel_add_apply, cantorKernel_smul_left_apply, cantorKernel_smul_right_apply,
        MulOpposite.unop_op, cantorKernel_neg_apply, cylindricalRat_sub_apply,
        cylindricalRat_one_apply, b, cantorKernel_ofFinset_apply]
      rcases idempotent_apply_eq_zero_or_one hs x with hx | hx <;>
        rcases idempotent_apply_eq_zero_or_one hs y with hy | hy
      · norm_num [hx, hy]
      · norm_num [hx, hy, hsr y hy]
      · have hzy0 : z.fst.1 y = 0 := by by_contra hne; simp [s, hne] at hy
        have hzu_x : z.fst.1 x * u.1 x = 1 := by
          have h := congrFun (congrArg Subtype.val (mul_cylInv z.fst)) x
          rwa [hx] at h
        have hzx_ne : z.fst.1 x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hzu_x; norm_num at hzu_x
        rw [hzy0] at hw_snd
        have hlin : z.fst.1 x * (z.fst.1 x * w.snd (x, y) + z.snd (x, y) * w.fst.1 y) = 0 := by
          linarith
        have hinner : z.fst.1 x * w.snd (x, y) + z.snd (x, y) * w.fst.1 y = 0 :=
          (mul_eq_zero.mp hlin).resolve_left hzx_ne
        have hw_val : w.snd (x, y) = -(u.1 x * z.snd (x, y)) * w.fst.1 y := by
          calc w.snd (x, y) = (u.1 x * z.fst.1 x) * w.snd (x, y) := by
                rw [mul_comm (u.1 x), hzu_x, one_mul]
            _ = u.1 x * (z.fst.1 x * w.snd (x, y)) := mul_assoc _ _ _
            _ = u.1 x * (-(z.snd (x, y) * w.fst.1 y)) := by congr 1; linarith
            _ = -(u.1 x * z.snd (x, y)) * w.fst.1 y := by ring
        simp only [hx, hy, and_self, ite_true, hw_val]; ring
      · have hwy0 : w.fst.1 y = 0 := hsr y hy
        rw [hwy0] at hw_snd
        have hzx_ne : z.fst.1 x ≠ 0 := by intro h0; simp [s, h0] at hx
        have hw0 : w.snd (x, y) = 0 := by
          have hprod : (z.fst.1 x * z.fst.1 x) * w.snd (x, y) = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hzx_ne hzx_ne)
        norm_num [hx, hy, hwy0, hw0]

/-- Two $*$-projections in `CantorTrivExt` sharing the same first coordinate are Murray–von Neumann
equivalent (`ProjEquiv`). -/
theorem projEquiv_cantorTrivExt_of_fst_eq {E₁ E₂ : CantorTrivExt}
    (hE₁ : IsStarProjection E₁) (hE₂ : IsStarProjection E₂) (hfst : E₁.fst = E₂.fst) :
    ProjEquiv E₁ E₂ := by
  classical
  obtain ⟨hr, hsymm₁, hdiag₁⟩ := (isStarProjection_cantorTrivExt_iff E₁).mp hE₁
  obtain ⟨_, hsymm₂, hdiag₂⟩ := (isStarProjection_cantorTrivExt_iff E₂).mp hE₂
  let r := E₁.fst
  let z : CantorKernel :=
    CantorKernel.ofFinset (E₁.snd.1.support ∪ E₂.snd.1.support)
      (fun ij ↦
        if r.1 ij.1 = 1 ∧ r.1 ij.2 = 0 then E₁.snd ij
        else if r.1 ij.1 = 0 ∧ r.1 ij.2 = 1 then E₂.snd ij
        else 0)
      fun x y hne ↦ by
        rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
          cantorKernel_toFinsupp_apply, cantorKernel_toFinsupp_apply]
        split_ifs at hne
        · exact Or.inl hne
        · exact Or.inr hne
        · exact (hne rfl).elim
  let w : CantorTrivExt := cantorExtMk r z
  refine projEquiv_iff.mpr ⟨hE₁, hE₂, w, ?_, ?_⟩
  · refine TrivSqZeroExt.ext (by simp [w, r, hr.eq]) (cantorKernel_ext fun x y ↦ ?_)
    simp only [w, TrivSqZeroExt.snd_mul, fst_star_cantorTrivExt, fst_cantorExtMk,
      snd_cantorExtMk, cantorKernel_add_apply, cantorKernel_smul_left_apply,
      cantorKernel_smul_right_apply, MulOpposite.unop_op, snd_star_cantorTrivExt_apply, z,
      cantorKernel_ofFinset_apply]
    rcases idempotent_apply_eq_zero_or_one hr x with hx | hx <;>
      rcases idempotent_apply_eq_zero_or_one hr y with hy | hy
    · norm_num [r, hx, hy, hdiag₁ x y (hx.trans hy.symm)]
    · norm_num [r, hx, hy, hsymm₁ y x]
    · norm_num [r, hx, hy]
    · norm_num [r, hx, hy, hdiag₁ x y (hx.trans hy.symm)]
  · refine TrivSqZeroExt.ext
      (by simp only [w, r, TrivSqZeroExt.fst_mul, fst_star_cantorTrivExt, fst_cantorExtMk, hr.eq]
          exact hfst)
      (cantorKernel_ext fun x y ↦ ?_)
    simp only [w, TrivSqZeroExt.snd_mul, fst_star_cantorTrivExt, fst_cantorExtMk,
      snd_cantorExtMk, cantorKernel_add_apply, cantorKernel_smul_left_apply,
      cantorKernel_smul_right_apply, MulOpposite.unop_op, snd_star_cantorTrivExt_apply, z,
      cantorKernel_ofFinset_apply]
    have hdiag₂' : ∀ u v : ℕ → Bool, r.1 u = r.1 v → E₂.snd (u, v) = 0 := fun u v huv ↦
      hdiag₂ u v (by simpa only [r, hfst] using huv)
    rcases idempotent_apply_eq_zero_or_one hr x with hx | hx <;>
      rcases idempotent_apply_eq_zero_or_one hr y with hy | hy
    · norm_num [r, hx, hy, hdiag₂' x y (hx.trans hy.symm)]
    · norm_num [r, hx, hy]
    · norm_num [r, hx, hy, hsymm₂ y x]
    · norm_num [r, hx, hy, hdiag₂' x y (hx.trans hy.symm)]

/-- Necessary off-diagonal kernel agreement for two bundled $*$-projections $P, Q$ in
`StarProjection CantorTrivExt` to possess a greatest lower bound $M$: whenever $p(x) = q(x) = 1$ and
$p(y) = q(y) = 0$, the kernels of $P$ and $Q$ must agree at $(x, y)$. -/
theorem snd_eq_of_isGLB_cantorTrivExt {P Q M : StarProjection CantorTrivExt}
    (hM : IsGLB {P, Q} M) {x₀ y₀ : ℕ → Bool}
    (hpx₀ : (P : CantorTrivExt).fst.1 x₀ = 1) (hqx₀ : (Q : CantorTrivExt).fst.1 x₀ = 1)
    (hpy₀ : (P : CantorTrivExt).fst.1 y₀ = 0) (hqy₀ : (Q : CantorTrivExt).fst.1 y₀ = 0) :
    (P : CantorTrivExt).snd (x₀, y₀) = (Q : CantorTrivExt).snd (x₀, y₀) := by
  classical
  by_contra h_neq
  let p := (P : CantorTrivExt).fst
  let b := (P : CantorTrivExt).snd
  let q := (Q : CantorTrivExt).fst
  let c := (Q : CantorTrivExt).snd
  let u := (M : CantorTrivExt).fst
  let d := (M : CantorTrivExt).snd
  have hMP : M ≤ P := hM.1 (by simp)
  have hMQ : M ≤ Q := hM.1 (by simp)
  obtain ⟨hp, _, _⟩ := (isStarProjection_cantorTrivExt_iff _).mp P.isStarProjection
  obtain ⟨hq, _, _⟩ := (isStarProjection_cantorTrivExt_iff _).mp Q.isStarProjection
  obtain ⟨hu, hsymm_d, hdiag_d⟩ := (isStarProjection_cantorTrivExt_iff _).mp M.isStarProjection
  obtain ⟨hup, hdb⟩ := le_cantorTrivExt_iff.mp hMP
  obtain ⟨huq, hdc⟩ := le_cantorTrivExt_iff.mp hMQ
  have hux₀ : u.1 x₀ = 0 := by
    rcases idempotent_apply_eq_zero_or_one hu x₀ with hx0 | hx1
    · exact hx0
    · exact absurd ((hdb x₀ y₀ hx1 hpy₀).symm.trans (hdc x₀ y₀ hx1 hqy₀)) h_neq
  let r₀ : cylindricalRat := p * q - u
  have hr₀_x₀ : r₀.1 x₀ = 1 := by change p.1 x₀ * q.1 x₀ - u.1 x₀ = 1; rw [hpx₀, hqx₀, hux₀]; ring
  let F : Finset (ℕ → Bool) :=
    b.1.support.image Prod.fst ∪ c.1.support.image Prod.fst ∪ d.1.support.image Prod.fst
  obtain ⟨v, hv_idem, hv_ne, hvr₀, hvF⟩ := exists_disjoint_cylinder hr₀_x₀ F
  have hv_imp : ∀ x : ℕ → Bool, v.1 x = 1 → p.1 x = 1 ∧ q.1 x = 1 ∧ u.1 x = 0 := fun x hvx ↦ by
    have hr1 : r₀.1 x = 1 := by
      have hmul : v.1 x * r₀.1 x = v.1 x := congrFun (congrArg Subtype.val hvr₀) x
      rw [hvx, one_mul] at hmul; exact hmul
    change p.1 x * q.1 x - u.1 x = 1 at hr1
    rcases idempotent_apply_eq_zero_or_one hp x with hpx | hpx <;>
      rcases idempotent_apply_eq_zero_or_one hq x with hqx | hqx <;>
      rcases idempotent_apply_eq_zero_or_one hu x with hux | hux <;>
      rw [hpx, hqx, hux] at hr1 <;> norm_num at hr1
    exact ⟨hpx, hqx, hux⟩
  have hv_b_zero : ∀ x y : ℕ → Bool, v.1 x = 1 → b (x, y) = 0 := fun x y hvx ↦ by
    by_contra hne
    linarith [hvF x (Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨(x, y), Finsupp.mem_support_iff.mpr hne, rfl⟩)]
  have hv_c_zero : ∀ x y : ℕ → Bool, v.1 x = 1 → c (x, y) = 0 := fun x y hvx ↦ by
    by_contra hne
    linarith [hvF x (Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨(x, y), Finsupp.mem_support_iff.mpr hne, rfl⟩)]
  have hv_d_zero : ∀ x y : ℕ → Bool, v.1 x = 1 → d (x, y) = 0 := fun x y hvx ↦ by
    by_contra hne
    linarith [hvF x (Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨(x, y), Finsupp.mem_support_iff.mpr hne, rfl⟩)]
  have huv_idem : IsIdempotentElem (u + v) := by
    refine cylindricalRat_ext fun x ↦ ?_
    change (u.1 x + v.1 x) * (u.1 x + v.1 x) = u.1 x + v.1 x
    rcases idempotent_apply_eq_zero_or_one hv_idem x with hvx | hvx
    · rcases idempotent_apply_eq_zero_or_one hu x with hux | hux <;> rw [hvx, hux] <;> ring
    · rw [hvx, (hv_imp x hvx).2.2]; ring
  have hM'_proj : IsStarProjection (cantorExtMk (u + v) d) := by
    rw [isStarProjection_cantorTrivExt_iff]
    refine ⟨huv_idem, hsymm_d, fun x y huv_eq ↦ ?_⟩
    rcases idempotent_apply_eq_zero_or_one hv_idem x with hvx | hvx
    · rcases idempotent_apply_eq_zero_or_one hv_idem y with hvy | hvy
      · simp only [fst_cantorExtMk, cylindricalRat_add_apply, hvx, hvy] at huv_eq
        exact hdiag_d x y (by linarith)
      · rw [snd_cantorExtMk, hsymm_d x y]; exact hv_d_zero y x hvy
    · rw [snd_cantorExtMk]; exact hv_d_zero x y hvx
  let M' : StarProjection CantorTrivExt := ⟨cantorExtMk (u + v) d, hM'_proj⟩
  have huv_split : ∀ x : ℕ → Bool, (u + v).1 x = 1 → u.1 x = 1 ∨ v.1 x = 1 := fun x hx ↦ by
    change u.1 x + v.1 x = 1 at hx
    rcases idempotent_apply_eq_zero_or_one hu x with hux | hux
    · rw [hux, zero_add] at hx; exact Or.inr hx
    · exact Or.inl hux
  have hM'P : M' ≤ P := le_cantorTrivExt_iff.mpr
    ⟨fun x hx ↦ (huv_split x hx).elim (hup x) fun hvx ↦ (hv_imp x hvx).1,
      fun x y hx hpy ↦ (huv_split x hx).elim (fun hux ↦ hdb x y hux hpy)
        fun hvx ↦ (hv_d_zero x y hvx).trans (hv_b_zero x y hvx).symm⟩
  have hM'Q : M' ≤ Q := le_cantorTrivExt_iff.mpr
    ⟨fun x hx ↦ (huv_split x hx).elim (huq x) fun hvx ↦ (hv_imp x hvx).2.1,
      fun x y hx hqy ↦ (huv_split x hx).elim (fun hux ↦ hdc x y hux hqy)
        fun hvx ↦ (hv_d_zero x y hvx).trans (hv_c_zero x y hvx).symm⟩
  have hM'M : M' ≤ M := hM.2 (by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]; exact ⟨hM'P, hM'Q⟩)
  obtain ⟨huv_le_u, _⟩ := le_cantorTrivExt_iff.mp hM'M
  refine hv_ne (cylindricalRat_ext fun x ↦ ?_)
  rcases idempotent_apply_eq_zero_or_one hv_idem x with hvx | hvx
  · exact hvx
  · have hux0 : u.1 x = 0 := (hv_imp x hvx).2.2
    have huv1 : (M' : CantorTrivExt).fst.1 x = 1 := by
      simp only [M', fst_cantorExtMk, cylindricalRat_add_apply, hux0, hvx, zero_add]
    linarith [huv_le_u x huv1]

/-- Whenever a greatest lower bound $M$ of $\{P, Q\}$ exists in `StarProjection CantorTrivExt`, its
first coordinate equals $P.\mathrm{fst} \cdot Q.\mathrm{fst}$. -/
theorem fst_eq_mul_of_isGLB_cantorTrivExt {P Q M : StarProjection CantorTrivExt}
    (hM : IsGLB {P, Q} M) :
    (M : CantorTrivExt).fst = (P : CantorTrivExt).fst * (Q : CantorTrivExt).fst := by
  classical
  have hMP : M ≤ P := hM.1 (by simp)
  have hMQ : M ≤ Q := hM.1 (by simp)
  obtain ⟨hp, hsymm_b, _⟩ :=
    (isStarProjection_cantorTrivExt_iff (P : CantorTrivExt)).mp P.isStarProjection
  obtain ⟨hq, hsymm_c, _⟩ :=
    (isStarProjection_cantorTrivExt_iff (Q : CantorTrivExt)).mp Q.isStarProjection
  obtain ⟨hu, _, _⟩ :=
    (isStarProjection_cantorTrivExt_iff (M : CantorTrivExt)).mp M.isStarProjection
  obtain ⟨hup, _⟩ := le_cantorTrivExt_iff.mp hMP
  obtain ⟨huq, _⟩ := le_cantorTrivExt_iff.mp hMQ
  let d₀ : CantorKernel :=
    CantorKernel.ofFinset ((P : CantorTrivExt).snd.1.support ∪ (Q : CantorTrivExt).snd.1.support)
      (fun ij ↦
        if (P : CantorTrivExt).fst.1 ij.1 * (Q : CantorTrivExt).fst.1 ij.1 = 1 ∧
            (P : CantorTrivExt).fst.1 ij.2 = 0 then (P : CantorTrivExt).snd ij
        else if (P : CantorTrivExt).fst.1 ij.1 * (Q : CantorTrivExt).fst.1 ij.1 = 1 ∧
            (Q : CantorTrivExt).fst.1 ij.2 = 0 then (Q : CantorTrivExt).snd ij
        else if (P : CantorTrivExt).fst.1 ij.1 = 0 ∧
            (P : CantorTrivExt).fst.1 ij.2 * (Q : CantorTrivExt).fst.1 ij.2 = 1 then
            (P : CantorTrivExt).snd ij
        else if (Q : CantorTrivExt).fst.1 ij.1 = 0 ∧
            (P : CantorTrivExt).fst.1 ij.2 * (Q : CantorTrivExt).fst.1 ij.2 = 1 then
            (Q : CantorTrivExt).snd ij
        else 0)
      fun x y hne ↦ by
        rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
          cantorKernel_toFinsupp_apply, cantorKernel_toFinsupp_apply]
        split_ifs at hne
        · exact Or.inl hne
        · exact Or.inr hne
        · exact Or.inl hne
        · exact Or.inr hne
        · exact (hne rfl).elim
  have hd₀_proj : IsStarProjection (cantorExtMk ((P : CantorTrivExt).fst * (Q : CantorTrivExt).fst)
      d₀) := by
    rw [isStarProjection_cantorTrivExt_iff]
    refine ⟨hp.mul hq, fun x y ↦ ?_, fun x y hpq_eq ↦ ?_⟩
    · simp only [snd_cantorExtMk, d₀, cantorKernel_ofFinset_apply]
      rcases idempotent_apply_eq_zero_or_one hp x with hpx | hpx <;>
        rcases idempotent_apply_eq_zero_or_one hq x with hqx | hqx <;>
        rcases idempotent_apply_eq_zero_or_one hp y with hpy | hpy <;>
        rcases idempotent_apply_eq_zero_or_one hq y with hqy | hqy <;>
        norm_num [hpx, hqx, hpy, hqy, hsymm_b x y, hsymm_c x y]
    · simp only [fst_cantorExtMk, cylindricalRat_mul_apply] at hpq_eq
      simp only [snd_cantorExtMk, d₀, cantorKernel_ofFinset_apply]
      rcases idempotent_apply_eq_zero_or_one (hp.mul hq) x with hx0 | hx1
      · simp only [cylindricalRat_mul_apply] at hx0
        norm_num [hx0, hpq_eq.symm.trans hx0]
      · simp only [cylindricalRat_mul_apply] at hx1
        obtain ⟨hpx1, hqx1⟩ := eq_one_of_idem_mul_eq_one hp hq hx1
        obtain ⟨hpy1, hqy1⟩ := eq_one_of_idem_mul_eq_one hp hq (hpq_eq.symm.trans hx1)
        norm_num [hpx1, hqx1, hpy1, hqy1]
  let M₀ : StarProjection CantorTrivExt :=
    ⟨cantorExtMk ((P : CantorTrivExt).fst * (Q : CantorTrivExt).fst) d₀, hd₀_proj⟩
  have hM₀P : M₀ ≤ P := by
    refine le_cantorTrivExt_iff.mpr ⟨fun x hx ↦ ?_, fun x y hx hpy ↦ ?_⟩
    · simp only [M₀, fst_cantorExtMk, cylindricalRat_mul_apply] at hx
      exact (eq_one_of_idem_mul_eq_one hp hq hx).1
    · simp only [M₀, fst_cantorExtMk, cylindricalRat_mul_apply] at hx
      simp only [M₀, snd_cantorExtMk, d₀, cantorKernel_ofFinset_apply]; norm_num [hx, hpy]
  have hM₀Q : M₀ ≤ Q := by
    refine le_cantorTrivExt_iff.mpr ⟨fun x hx ↦ ?_, fun x y hx hqy ↦ ?_⟩
    · simp only [M₀, fst_cantorExtMk, cylindricalRat_mul_apply] at hx
      exact (eq_one_of_idem_mul_eq_one hp hq hx).2
    · simp only [M₀, fst_cantorExtMk, cylindricalRat_mul_apply] at hx
      obtain ⟨hpx1, hqx1⟩ := eq_one_of_idem_mul_eq_one hp hq hx
      rcases idempotent_apply_eq_zero_or_one hp y with hpy | hpy
      · have hbc := snd_eq_of_isGLB_cantorTrivExt hM hpx1 hqx1 hpy hqy
        simp only [M₀, snd_cantorExtMk, d₀, cantorKernel_ofFinset_apply]; norm_num [hx, hpy, hbc]
      · simp only [M₀, snd_cantorExtMk, d₀, cantorKernel_ofFinset_apply]; norm_num [hx, hpy, hqy]
  have hM₀M : M₀ ≤ M := hM.2 (by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]; exact ⟨hM₀P, hM₀Q⟩)
  obtain ⟨hpq_le_u, _⟩ := le_cantorTrivExt_iff.mp hM₀M
  refine cylindricalRat_ext fun x ↦ ?_
  simp only [cylindricalRat_mul_apply]
  rcases idempotent_apply_eq_zero_or_one hu x with hux | hux
  · rcases idempotent_apply_eq_zero_or_one hp x with hpx | hpx <;>
      rcases idempotent_apply_eq_zero_or_one hq x with hqx | hqx
    · rw [hux, hpx, hqx, mul_zero]
    · rw [hux, hpx, zero_mul]
    · rw [hux, hqx, mul_zero]
    · have hpq1 : (M₀ : CantorTrivExt).fst.1 x = 1 := by
        simp only [M₀, fst_cantorExtMk, cylindricalRat_mul_apply, hpx, hqx, mul_one]
      linarith [hpq_le_u x hpq1]
  · rw [hux, hup x hux, huq x hux, mul_one]

/-- `CantorTrivExt` satisfies `HasParallelogramLaw`: whenever both $P \wedge Q$ and $P \vee Q$
exist in `StarProjection CantorTrivExt`, $(P - (P \wedge Q)) \sim ((P \vee Q) - Q)$. -/
theorem hasParallelogramLaw_cantorTrivExt : HasParallelogramLaw CantorTrivExt := by
  rw [hasParallelogramLaw_def]
  intro P Q M J hM hJ
  have hMP : M ≤ P := hM.1 (by simp)
  have hQJ : Q ≤ J := hJ.1 (by simp)
  have hE₁ : IsStarProjection ((P : CantorTrivExt) - (M : CantorTrivExt)) :=
    StarProjection.sub_isStarProjection_of_le hMP
  have hE₂ : IsStarProjection ((J : CantorTrivExt) - (Q : CantorTrivExt)) :=
    StarProjection.sub_isStarProjection_of_le hQJ
  have hM_fst : (M : CantorTrivExt).fst = (P : CantorTrivExt).fst * (Q : CantorTrivExt).fst :=
    fst_eq_mul_of_isGLB_cantorTrivExt hM
  have hJ_compl : IsGLB {P.compl, Q.compl} J.compl :=
    StarProjection.isGLB_compl_iff_isLUB.mpr hJ
  have hJc_fst : (J.compl : CantorTrivExt).fst =
      (P.compl : CantorTrivExt).fst * (Q.compl : CantorTrivExt).fst :=
    fst_eq_mul_of_isGLB_cantorTrivExt hJ_compl
  refine projEquiv_cantorTrivExt_of_fst_eq hE₁ hE₂ ?_
  simp only [TrivSqZeroExt.fst_sub, hM_fst]
  have hJ_fst : (J : CantorTrivExt).fst =
      1 - (1 - (P : CantorTrivExt).fst) * (1 - (Q : CantorTrivExt).fst) := by
    simp only [StarProjection.coe_compl, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one] at hJc_fst
    calc (J : CantorTrivExt).fst = 1 - (1 - (J : CantorTrivExt).fst) := by ring
      _ = 1 - (1 - (P : CantorTrivExt).fst) * (1 - (Q : CantorTrivExt).fst) := by rw [hJc_fst]
  rw [hJ_fst]; ring

/-- All-`false` point $x_0 \in \{0, 1\}^{\mathbb{N}}$. -/
def cantorPtZero : ℕ → Bool := fun _ ↦ false

/-- All-`true` point $y_0 \in \{0, 1\}^{\mathbb{N}}$. -/
def cantorPtOne : ℕ → Bool := fun _ ↦ true

private theorem cantorPtZero_ne_cantorPtOne : cantorPtZero ≠ cantorPtOne := by
  intro h
  have h0 := congrFun h 0
  simp [cantorPtZero, cantorPtOne] at h0

/-- Basic clopen indicator $s_0(x) = [x(0) = \mathrm{false}]$ in `cylindricalRat`. -/
def cantorCylS₀ : cylindricalRat :=
  ⟨fun x ↦ if x 0 = false then 1 else 0,
    ⟨1, fun x y hxy ↦ by simp only [hxy 0 Nat.zero_lt_one]⟩⟩

private theorem isIdempotentElem_cantorCylS₀ : IsIdempotentElem cantorCylS₀ := by
  refine cylindricalRat_ext fun x ↦ ?_
  change cantorCylS₀.1 x * cantorCylS₀.1 x = cantorCylS₀.1 x
  simp only [cantorCylS₀]; split_ifs <;> ring

/-- First counterexample projection $e = (s_0, 0) \in \mathrm{CantorTrivExt}$. -/
noncomputable def cantorProjE : CantorTrivExt := cantorExtMk cantorCylS₀ 0

/-- Second counterexample projection $f = (1 - s_0, \delta_{(x_0, y_0)} + \delta_{(y_0, x_0)})$ in
`CantorTrivExt`. -/
noncomputable def cantorProjF : CantorTrivExt :=
  cantorExtMk (1 - cantorCylS₀)
    ⟨Finsupp.single (cantorPtZero, cantorPtOne) 1 +
      Finsupp.single (cantorPtOne, cantorPtZero) 1⟩

/-- `cantorProjE` is a $*$-projection in `CantorTrivExt`. -/
theorem isStarProjection_cantorProjE : IsStarProjection cantorProjE := by
  rw [isStarProjection_cantorTrivExt_iff]
  exact ⟨isIdempotentElem_cantorCylS₀, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `cantorProjF` is a $*$-projection in `CantorTrivExt`. -/
theorem isStarProjection_cantorProjF : IsStarProjection cantorProjF := by
  classical
  rw [isStarProjection_cantorTrivExt_iff]
  have hne : (cantorPtZero, cantorPtOne) ≠ (cantorPtOne, cantorPtZero) := fun h ↦
    cantorPtZero_ne_cantorPtOne (Prod.mk.inj h).1
  refine ⟨isIdempotentElem_cantorCylS₀.one_sub, fun x y ↦ ?_, fun x y h1s ↦ ?_⟩
  · simp only [cantorProjF, snd_cantorExtMk, cantorKernel_mk_apply, Finsupp.add_apply,
      Finsupp.single_apply]
    by_cases h1 : (cantorPtZero, cantorPtOne) = (x, y)
    · rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
      simp [hne, Ne.symm hne]
    · by_cases h2 : (cantorPtOne, cantorPtZero) = (x, y)
      · rcases Prod.mk.inj h2.symm with ⟨rfl, rfl⟩
        simp [hne, Ne.symm hne]
      · have h1' : (cantorPtZero, cantorPtOne) ≠ (y, x) := fun h ↦
          h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        have h2' : (cantorPtOne, cantorPtZero) ≠ (y, x) := fun h ↦
          h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        simp [h1, h2, h1', h2']
  · simp only [cantorProjF, fst_cantorExtMk, cylindricalRat_sub_apply,
      cylindricalRat_one_apply] at h1s
    simp only [cantorProjF, snd_cantorExtMk, cantorKernel_mk_apply, Finsupp.add_apply,
      Finsupp.single_apply]
    have hs_eq : cantorCylS₀.1 x = cantorCylS₀.1 y := by linarith
    have h1 : (cantorPtZero, cantorPtOne) ≠ (x, y) := by
      rintro ⟨rfl, rfl⟩; simp [cantorCylS₀, cantorPtZero, cantorPtOne] at hs_eq
    have h2 : (cantorPtOne, cantorPtZero) ≠ (x, y) := by
      rintro ⟨rfl, rfl⟩; simp [cantorCylS₀, cantorPtZero, cantorPtOne] at hs_eq
    simp [h1, h2]

/-- The binary meet `cantorProjE ∧ (1 - cantorProjF)` fails to exist in
`StarProjection CantorTrivExt`. -/
theorem not_exists_isGLB_cantorProjE_compl_cantorProjF :
    ¬ ∃ m : StarProjection CantorTrivExt,
      IsGLB {⟨cantorProjE, isStarProjection_cantorProjE⟩,
        (⟨cantorProjF, isStarProjection_cantorProjF⟩ : StarProjection CantorTrivExt).compl} m := by
  classical
  rintro ⟨m, hm⟩
  let P : StarProjection CantorTrivExt := ⟨cantorProjE, isStarProjection_cantorProjE⟩
  let Q : StarProjection CantorTrivExt :=
    (⟨cantorProjF, isStarProjection_cantorProjF⟩ : StarProjection CantorTrivExt).compl
  have hpx₀ : (P : CantorTrivExt).fst.1 cantorPtZero = 1 := by
    simp [P, cantorProjE, cantorCylS₀, cantorPtZero]
  have hqx₀ : (Q : CantorTrivExt).fst.1 cantorPtZero = 1 := by
    simp [Q, StarProjection.coe_compl, cantorProjF, cantorCylS₀, cantorPtZero]
  have hpy₀ : (P : CantorTrivExt).fst.1 cantorPtOne = 0 := by
    simp [P, cantorProjE, cantorCylS₀, cantorPtOne]
  have hqy₀ : (Q : CantorTrivExt).fst.1 cantorPtOne = 0 := by
    simp [Q, StarProjection.coe_compl, cantorProjF, cantorCylS₀, cantorPtOne]
  have hsnd := snd_eq_of_isGLB_cantorTrivExt hm hpx₀ hqx₀ hpy₀ hqy₀
  have hne : (cantorPtOne, cantorPtZero) ≠ (cantorPtZero, cantorPtOne) := fun h ↦
    cantorPtZero_ne_cantorPtOne (Prod.mk.inj h).2
  simp only [StarProjection.coe_compl, cantorProjE, cantorProjF, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_one, snd_cantorExtMk, cantorKernel_sub_apply, cantorKernel_zero_apply,
    cantorKernel_mk_apply, Finsupp.add_apply, Finsupp.single_apply, hne, ite_true,
    ite_false] at hsnd
  norm_num at hsnd

/-- The projections `cantorProjE` and `cantorProjF` in the generalized Rickart $*$-ring
`CantorTrivExt` (which satisfies `HasParallelogramLaw`) do not admit an orthogonal projection
decomposition. -/
theorem not_hasOrthogonalProjDecomp_cantorProjE_cantorProjF :
    ¬ HasOrthogonalProjDecomp cantorProjE cantorProjF := by
  classical
  rintro ⟨e', e'', f', f'', hdecomp⟩
  obtain ⟨he', he'', he_orth, he_sum, hf', _, hf_orth, hf_sum, heq, _, hfe''⟩ :=
    isOrthogonalProjDecomp_iff.mp hdecomp
  have he''e_orth : e'' * e' = 0 := mul_comm_zero_of_isStarProjection he' he'' he_orth
  have he''_le : (⟨e'', he''⟩ : StarProjection CantorTrivExt) ≤
      ⟨cantorProjE, isStarProjection_cantorProjE⟩ := by
    rw [StarProjection.le_def, StarProjection.coe_mk, StarProjection.coe_mk, he_sum, mul_add,
      he''e_orth, he''.isIdempotentElem.eq, zero_add]
  obtain ⟨_, hd₁_zero⟩ := le_cantorTrivExt_iff.mp he''_le
  obtain ⟨hu_idem, hsymm_d₁, _⟩ := (isStarProjection_cantorTrivExt_iff e'').mp he''
  have hs₀_x₀ : cantorCylS₀.1 cantorPtZero = 1 := by simp [cantorCylS₀, cantorPtZero]
  have hs₀_y₀ : cantorCylS₀.1 cantorPtOne = 0 := by simp [cantorCylS₀, cantorPtOne]
  have hu_x₀ : e''.fst.1 cantorPtZero = 0 := by
    rcases idempotent_apply_eq_zero_or_one hu_idem cantorPtZero with hx0 | hx1
    · exact hx0
    · have hd₁_xy : e''.snd (cantorPtZero, cantorPtOne) = 0 :=
        hd₁_zero cantorPtZero cantorPtOne hx1 hs₀_y₀
      have hd₁_yx : e''.snd (cantorPtOne, cantorPtZero) = 0 :=
        (hsymm_d₁ cantorPtOne cantorPtZero).trans hd₁_xy
      have hfe''_val := congrArg (fun z : CantorTrivExt ↦ z.snd (cantorPtOne, cantorPtZero)) hfe''
      have hne : (cantorPtZero, cantorPtOne) ≠ (cantorPtOne, cantorPtZero) := fun h ↦
        cantorPtZero_ne_cantorPtOne (Prod.mk.inj h).1
      simp only [cantorProjF, TrivSqZeroExt.snd_mul, fst_cantorExtMk, snd_cantorExtMk,
        TrivSqZeroExt.snd_zero, cantorKernel_add_apply, cantorKernel_smul_left_apply,
        cantorKernel_smul_right_apply, MulOpposite.unop_op, cantorKernel_zero_apply,
        cantorKernel_mk_apply, Finsupp.add_apply, Finsupp.single_apply, cylindricalRat_sub_apply,
        cylindricalRat_one_apply, hs₀_y₀, hd₁_yx, hx1, hne, ite_false, ite_true] at hfe''_val
      norm_num at hfe''_val
  have he'_x₀ : e'.fst.1 cantorPtZero = 1 := by
    have hsum := congrFun (congrArg Subtype.val (congrArg TrivSqZeroExt.fst he_sum)) cantorPtZero
    simp only [cantorProjE, fst_cantorExtMk, TrivSqZeroExt.fst_add, cylindricalRat_add_apply,
      hs₀_x₀, hu_x₀, add_zero] at hsum
    exact hsum.symm
  have hf'_mul : f' = f' * cantorProjF := by
    rw [hf_sum, mul_add, hf'.isIdempotentElem.eq, hf_orth, add_zero]
  have hf'_x₀ : f'.fst.1 cantorPtZero = 0 := by
    have hmul := congrFun (congrArg Subtype.val (congrArg TrivSqZeroExt.fst hf'_mul)) cantorPtZero
    simp only [TrivSqZeroExt.fst_mul, cantorProjF, fst_cantorExtMk, cylindricalRat_mul_apply,
      cylindricalRat_sub_apply, cylindricalRat_one_apply, hs₀_x₀, sub_self, mul_zero] at hmul
    exact hmul
  obtain ⟨_, _, w, hw1, hw2⟩ := projEquiv_iff.mp heq
  have he'_eq_f'_fst : e'.fst = f'.fst := by
    have h1 := congrArg TrivSqZeroExt.fst hw1
    have h2 := congrArg TrivSqZeroExt.fst hw2
    simp only [TrivSqZeroExt.fst_mul, fst_star_cantorTrivExt] at h1 h2
    exact h1.symm.trans h2
  have hcontra : e'.fst.1 cantorPtZero = f'.fst.1 cantorPtZero :=
    congrFun (congrArg Subtype.val he'_eq_f'_fst) cantorPtZero
  linarith

/-- `CantorTrivExt` is strictly generalized Rickart (`¬ IsRickartStarRing CantorTrivExt`). -/
theorem not_isRickartStarRing_cantorTrivExt : ¬ IsRickartStarRing CantorTrivExt := fun hR ↦
  not_hasOrthogonalProjDecomp_cantorProjE_cantorProjF
    (@IsRickartStarRing.hasOrthogonalProjDecomp CantorTrivExt _ _ hR
      hasParallelogramLaw_cantorTrivExt _ _ isStarProjection_cantorProjE
      isStarProjection_cantorProjF)

/-- Packaged counterexample: there exists a unital generalized Rickart $*$-ring $R$ satisfying the
parallelogram law together with two $*$-projections $e, f \in R$ admitting no orthogonal
decomposition. -/
theorem counterexample_orthogonalProjDecomp_genRickart :
    ∃ (R : Type) (_ : Ring R) (_ : StarRing R),
      IsGenRickartStarRing R ∧ HasParallelogramLaw R ∧
        ∃ e f : R, IsStarProjection e ∧ IsStarProjection f ∧ ¬ HasOrthogonalProjDecomp e f :=
  ⟨CantorTrivExt, inferInstance, inferInstance, inferInstance,
    hasParallelogramLaw_cantorTrivExt, cantorProjE, cantorProjF,
    isStarProjection_cantorProjE, isStarProjection_cantorProjF,
    not_hasOrthogonalProjDecomp_cantorProjE_cantorProjF⟩

end CantorCounterexample

end Papers.arxiv_2508_20842
