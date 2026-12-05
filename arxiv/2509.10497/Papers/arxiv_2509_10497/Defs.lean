module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Hasanuzzaman, Abhishikta Das, Sumit Som,
   "Relation-Theoretic Banach Contraction Principle in Topological Spaces with an Application",
   arXiv:2509.10497 (v1), https://arxiv.org/abs/2509.10497, DOI:
   https://doi.org/10.1007/s40995-026-02013-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relation-Theoretic and $g$-Metric Definitions for Contractions in Topological Spaces

Formalizes the foundational relation-theoretic and $g$-metric concepts on binary relations
$\mathcal{R}$ and real-valued functions $g : \Omega \times \Omega \to \mathbb{R}$:

1. **Relation-theoretic notions**: inverse relation $\mathcal{R}^{-1}$, symmetric closure
   $\mathcal{R}^s$, $\mathcal{R}$-comparability, $\mathcal{R}$-preserving sequences, transitivity,
   $T$-transitivity, $T$-closedness, finite paths of positive length, the path family
   $\Upsilon(u, v, \mathcal{R})$, and $\mathcal{R}$-connectedness, together with equivalences
   against `Relation.SymmGen` and `Relation.TransGen`.
2. **$g$-convergence, $g$-Cauchy, and $g$-$\mathcal{R}$ notions**: $g$-metric conditions
   (g1)–(g3) (and their relation-restricted variant), $g$-convergence, $g$-Cauchy sequences,
   $g$-completeness, $g$-$\mathcal{R}$-continuity, $g$-self-closedness,
   $g$-$\mathcal{R}$-completeness, the self-related set $\Omega(S; \mathcal{R})$, fixed-point set
   $F(S)$, and topologically $\mathcal{R}$-preserving contractions.
3. **Metric space bridges**: specialization of $g$-convergence, $g$-Cauchy, $g$-completeness,
   $g$-$\mathcal{R}$-continuity, and (g1)–(g3) to the metric distance function
   $(x, y) \mapsto d(x, y)$ on a `MetricSpace`.

## Main declarations

- `Papers.arxiv_2509_10497.relInv`, `Papers.arxiv_2509_10497.relSymmClosure`,
  `Papers.arxiv_2509_10497.IsRelComparative`, `Papers.arxiv_2509_10497.IsRelPreserving`,
  `Papers.arxiv_2509_10497.IsTransRel`, `Papers.arxiv_2509_10497.IsMapTransRel`,
  `Papers.arxiv_2509_10497.IsMapClosed`, `Papers.arxiv_2509_10497.IsRelPath`,
  `Papers.arxiv_2509_10497.relPaths`, `Papers.arxiv_2509_10497.IsRelConnected`.
- `Papers.arxiv_2509_10497.IsGMetricCond`, `Papers.arxiv_2509_10497.IsRelRestrictedGCond`,
  `Papers.arxiv_2509_10497.IsGConvergent`, `Papers.arxiv_2509_10497.IsGCauchy`,
  `Papers.arxiv_2509_10497.IsGComplete`, `Papers.arxiv_2509_10497.IsGRelContinuousAt`,
  `Papers.arxiv_2509_10497.IsGRelContinuous`, `Papers.arxiv_2509_10497.IsGSelfClosed`,
  `Papers.arxiv_2509_10497.IsGRelComplete`.
- `Papers.arxiv_2509_10497.relSelfSet`, `Papers.arxiv_2509_10497.fixedPointSet`,
  `Papers.arxiv_2509_10497.IsTopRelContraction`,
  `Papers.arxiv_2509_10497.IsTopBanachContraction`.

## Source correspondence

- `Manuscript_RTTBCP.tex` (`arXiv:2509.10497v1`):
  - Section 2 prose (transitivity, $T$-transitivity): `IsTransRel`, `IsMapTransRel`.
  - Section 2, Definition 2.1: `relInv`, `relSymmClosure`, `IsRelComparative`,
    `relSymmClosure_iff_isRelComparative`, `IsRelPreserving`.
  - Section 2, Definition 2.2: `IsMapClosed`.
  - Section 2, Definition 2.3: `IsRelPath`.
  - Section 2, Definition 2.4: `IsRelConnected`.
  - Section 2, Definition 2.5: `IsGConvergent`, `IsGCauchy`, `IsGComplete`.
  - Section 2, Definition 2.8: `IsGRelContinuousAt`, `IsGRelContinuous`, `IsGSelfClosed`,
    `IsGRelComplete`.
  - Section 3 notations (i)–(iii): `relSelfSet`, `relPaths`, `fixedPointSet`.
  - Section 3, Definition 3.1: `IsTopRelContraction`.

## Formalization notes

None in this definitions module (see `Papers/arxiv_2509_10497/README.md` for compiled statement
discrepancies and counterexamples).
-/

@[expose] public section

namespace Papers.arxiv_2509_10497

open Filter Topology

section RelationNotions

variable {Ω : Type*}

/-- Inverse binary relation $\mathcal{R}^{-1}$ defined by $(r, s) \in \mathcal{R}^{-1} \iff
(s, r) \in \mathcal{R}$. -/
def relInv (R : Ω → Ω → Prop) : Ω → Ω → Prop :=
  flip R

/-- Definitional unfolding of `relInv`. -/
lemma relInv_def (R : Ω → Ω → Prop) : relInv R = flip R := rfl

/-- Evaluation of the inverse relation `relInv`. -/
@[simp, grind =]
theorem relInv_apply (R : Ω → Ω → Prop) (r s : Ω) : relInv R r s ↔ R s r :=
  Iff.rfl

/-- Symmetric closure $\mathcal{R}^s = \mathcal{R} \cup \mathcal{R}^{-1}$ of a binary relation
$\mathcal{R}$. -/
def relSymmClosure (R : Ω → Ω → Prop) : Ω → Ω → Prop :=
  Relation.SymmGen R

/-- Definitional unfolding of `relSymmClosure`. -/
lemma relSymmClosure_def (R : Ω → Ω → Prop) : relSymmClosure R = Relation.SymmGen R := rfl

/-- Evaluation of the symmetric closure `relSymmClosure`. -/
@[simp, grind =]
theorem relSymmClosure_apply (R : Ω → Ω → Prop) (r s : Ω) :
    relSymmClosure R r s ↔ R r s ∨ R s r :=
  Iff.rfl

/-- Symmetry of `relSymmClosure`. -/
theorem relSymmClosure_symm {R : Ω → Ω → Prop} {r s : Ω} (h : relSymmClosure R r s) :
    relSymmClosure R s r :=
  Relation.SymmGen.symm h

/-- Two elements $r, s \in \Omega$ are $\mathcal{R}$-comparative, written $[r, s] \in \mathcal{R}$,
if either $(r, s) \in \mathcal{R}$ or $(s, r) \in \mathcal{R}$. -/
def IsRelComparative (R : Ω → Ω → Prop) (r s : Ω) : Prop :=
  R r s ∨ R s r

/-- Definitional unfolding of `IsRelComparative`. -/
lemma isRelComparative_def (R : Ω → Ω → Prop) (r s : Ω) :
    IsRelComparative R r s = (R r s ∨ R s r) := rfl

/-- Unfolding equivalence for `IsRelComparative`. -/
@[simp, grind =]
theorem isRelComparative_iff (R : Ω → Ω → Prop) (r s : Ω) :
    IsRelComparative R r s ↔ R r s ∨ R s r :=
  Iff.rfl

/-- Equivalence $(r, s) \in \mathcal{R}^s \iff [r, s] \in \mathcal{R}$. -/
theorem relSymmClosure_iff_isRelComparative (R : Ω → Ω → Prop) (r s : Ω) :
    relSymmClosure R r s ↔ IsRelComparative R r s :=
  Iff.rfl

/-- A sequence $\{r_n\}_{n \in \mathbb{N}_0}$ in $\Omega$ is $\mathcal{R}$-preserving if
$(r_n, r_{n+1}) \in \mathcal{R}$ for every $n \in \mathbb{N}_0$. -/
def IsRelPreserving (R : Ω → Ω → Prop) (r : ℕ → Ω) : Prop :=
  ∀ n : ℕ, R (r n) (r (n + 1))

/-- Definitional unfolding of `IsRelPreserving`. -/
lemma isRelPreserving_def (R : Ω → Ω → Prop) (r : ℕ → Ω) :
    IsRelPreserving R r = ∀ n : ℕ, R (r n) (r (n + 1)) := rfl

/-- Unfolding equivalence for `IsRelPreserving`. -/
@[simp, grind =]
theorem isRelPreserving_iff (R : Ω → Ω → Prop) (r : ℕ → Ω) :
    IsRelPreserving R r ↔ ∀ n : ℕ, R (r n) (r (n + 1)) :=
  Iff.rfl

/-- A binary relation $\mathcal{R}$ on $\Omega$ is transitive if $(r, s) \in \mathcal{R}$ and
$(s, w) \in \mathcal{R}$ imply $(r, w) \in \mathcal{R}$ for all $r, s, w \in \Omega$. -/
def IsTransRel (R : Ω → Ω → Prop) : Prop :=
  ∀ ⦃r s w : Ω⦄, R r s → R s w → R r w

/-- Definitional unfolding of `IsTransRel`. -/
lemma isTransRel_def (R : Ω → Ω → Prop) :
    IsTransRel R = ∀ ⦃r s w : Ω⦄, R r s → R s w → R r w := rfl

/-- Unfolding equivalence for `IsTransRel`. -/
@[simp, grind =]
theorem isTransRel_iff (R : Ω → Ω → Prop) :
    IsTransRel R ↔ ∀ ⦃r s w : Ω⦄, R r s → R s w → R r w :=
  Iff.rfl

/-- Equivalence between `IsTransRel R` and Mathlib's `IsTrans Ω R`. -/
theorem isTransRel_iff_isTrans (R : Ω → Ω → Prop) : IsTransRel R ↔ IsTrans Ω R :=
  ⟨fun h ↦ ⟨fun _ _ _ hrs hsw ↦ h hrs hsw⟩, fun h _ _ _ hrs hsw ↦ h.trans _ _ _ hrs hsw⟩

/-- For a self-map $T : \Omega \to \Omega$, a binary relation $\mathcal{R}$ is $T$-transitive if
it is transitive on the image $T(\Omega)$. -/
def IsMapTransRel (T : Ω → Ω) (R : Ω → Ω → Prop) : Prop :=
  ∀ ⦃r s w : Ω⦄, R (T r) (T s) → R (T s) (T w) → R (T r) (T w)

/-- Definitional unfolding of `IsMapTransRel`. -/
lemma isMapTransRel_def (T : Ω → Ω) (R : Ω → Ω → Prop) :
    IsMapTransRel T R = ∀ ⦃r s w : Ω⦄, R (T r) (T s) → R (T s) (T w) → R (T r) (T w) := rfl

/-- Unfolding equivalence for `IsMapTransRel`. -/
@[simp, grind =]
theorem isMapTransRel_iff (T : Ω → Ω) (R : Ω → Ω → Prop) :
    IsMapTransRel T R ↔ ∀ ⦃r s w : Ω⦄, R (T r) (T s) → R (T s) (T w) → R (T r) (T w) :=
  Iff.rfl

/-- Every transitive relation on $\Omega$ is $T$-transitive for every self-map $T$. -/
theorem IsTransRel.isMapTransRel {R : Ω → Ω → Prop} (hR : IsTransRel R) (T : Ω → Ω) :
    IsMapTransRel T R :=
  fun _ _ _ hrs hsw ↦ hR hrs hsw

/-- A binary relation $\mathcal{R}$ on $\Omega$ is $T$-closed for a self-map $T : \Omega \to \Omega$
if $(r, s) \in \mathcal{R} \implies (T r, T s) \in \mathcal{R}$ for all $r, s \in \Omega$. -/
def IsMapClosed (T : Ω → Ω) (R : Ω → Ω → Prop) : Prop :=
  ∀ ⦃r s : Ω⦄, R r s → R (T r) (T s)

/-- Definitional unfolding of `IsMapClosed`. -/
lemma isMapClosed_def (T : Ω → Ω) (R : Ω → Ω → Prop) :
    IsMapClosed T R = ∀ ⦃r s : Ω⦄, R r s → R (T r) (T s) := rfl

/-- Unfolding equivalence for `IsMapClosed`. -/
@[simp, grind =]
theorem isMapClosed_iff (T : Ω → Ω) (R : Ω → Ω → Prop) :
    IsMapClosed T R ↔ ∀ ⦃r s : Ω⦄, R r s → R (T r) (T s) :=
  Iff.rfl

/-- Iterates of a $T$-closed relation preserve relatedness: $(r, s) \in \mathcal{R} \implies
(T^n r, T^n s) \in \mathcal{R}$ for all $n \in \mathbb{N}_0$. -/
theorem IsMapClosed.iterate {T : Ω → Ω} {R : Ω → Ω → Prop} (hT : IsMapClosed T R) :
    ∀ (n : ℕ) ⦃r s : Ω⦄, R r s → R (T^[n] r) (T^[n] s)
  | 0, _, _, hrs => hrs
  | n + 1, r, s, hrs => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hT (hT.iterate n hrs)

/-- If $r_0 \in \Omega$ satisfies $(r_0, T r_0) \in \mathcal{R}$ and $\mathcal{R}$ is $T$-closed,
then the Picard iterate sequence $n \mapsto T^n r_0$ is $\mathcal{R}$-preserving. -/
theorem IsMapClosed.isRelPreserving_iterate {T : Ω → Ω} {R : Ω → Ω → Prop}
    (hT : IsMapClosed T R) {r₀ : Ω} (hr₀ : R r₀ (T r₀)) :
    IsRelPreserving R (fun n ↦ T^[n] r₀) := by
  intro n
  dsimp only
  rw [Function.iterate_succ_apply]
  exact hT.iterate n hr₀

/-- A finite sequence $p : \mathrm{Fin}(n + 1) \to \Omega$ is an $\mathcal{R}$-path from $r$ to
$s$ of length $n$ if $p_0 = r$, $p_n = s$, and $(p_i, p_{i+1}) \in \mathcal{R}$ for every
$0 \le i < n$. -/
def IsRelPath (R : Ω → Ω → Prop) (n : ℕ) (r s : Ω) (p : Fin (n + 1) → Ω) : Prop :=
  p 0 = r ∧ p (Fin.last n) = s ∧ ∀ i : Fin n, R (p i.castSucc) (p i.succ)

/-- Definitional unfolding of `IsRelPath`. -/
lemma isRelPath_def (R : Ω → Ω → Prop) (n : ℕ) (r s : Ω) (p : Fin (n + 1) → Ω) :
    IsRelPath R n r s p =
      (p 0 = r ∧ p (Fin.last n) = s ∧ ∀ i : Fin n, R (p i.castSucc) (p i.succ)) := rfl

/-- Unfolding equivalence for `IsRelPath`. -/
@[simp, grind =]
theorem isRelPath_iff (R : Ω → Ω → Prop) (n : ℕ) (r s : Ω) (p : Fin (n + 1) → Ω) :
    IsRelPath R n r s p ↔
      p 0 = r ∧ p (Fin.last n) = s ∧ ∀ i : Fin n, R (p i.castSucc) (p i.succ) :=
  Iff.rfl

/-- The family $\Upsilon(u, v, \mathcal{R})$ of all positive-length ($n \ge 1$) paths in
$\mathcal{R}$ from $u$ to $v$. -/
def relPaths (R : Ω → Ω → Prop) (u v : Ω) : Set (Σ n : ℕ, Fin (n + 1) → Ω) :=
  {q | 1 ≤ q.1 ∧ IsRelPath R q.1 u v q.2}

/-- Definitional unfolding of `relPaths`. -/
lemma relPaths_def (R : Ω → Ω → Prop) (u v : Ω) :
    relPaths R u v = {q | 1 ≤ q.1 ∧ IsRelPath R q.1 u v q.2} := rfl

/-- Membership characterization for `relPaths`. -/
@[simp, grind =]
theorem mem_relPaths (R : Ω → Ω → Prop) (u v : Ω) (q : Σ n : ℕ, Fin (n + 1) → Ω) :
    q ∈ relPaths R u v ↔ 1 ≤ q.1 ∧ IsRelPath R q.1 u v q.2 :=
  Iff.rfl

private lemma transGen_of_isRelPath {R : Ω → Ω → Prop} :
    ∀ {n : ℕ} {r s : Ω} {p : Fin (n + 1) → Ω}, 1 ≤ n → IsRelPath R n r s p →
      Relation.TransGen R r s
  | 0, _, _, _, hn, _ => by omega
  | 1, r, s, p, _, ⟨hp0, hplast, hstep⟩ => by
    have h01 : R (p 0) (p (Fin.last 1)) := hstep ⟨0, Nat.zero_lt_one⟩
    rw [hp0, hplast] at h01
    exact Relation.TransGen.single h01
  | n + 2, r, s, p, _, ⟨hp0, hplast, hstep⟩ => by
    let p' : Fin (n + 2) → Ω := fun i ↦ p i.castSucc
    have hp' : IsRelPath R (n + 1) r (p (Fin.last (n + 1)).castSucc) p' :=
      ⟨hp0, rfl, fun i ↦ by simpa [p'] using hstep i.castSucc⟩
    have hprev := transGen_of_isRelPath (n := n + 1) (by omega) hp'
    have hlast : R (p (Fin.last (n + 1)).castSucc) s := by
      rw [← hplast]
      simpa using hstep (Fin.last (n + 1))
    exact hprev.tail hlast

private lemma exists_isRelPath_of_transGen {R : Ω → Ω → Prop} {u v : Ω}
    (h : Relation.TransGen R u v) :
    ∃ (n : ℕ) (p : Fin (n + 1) → Ω), 1 ≤ n ∧ IsRelPath R n u v p := by
  induction h with
  | @single b huv =>
    refine ⟨1, ![u, b], le_rfl, rfl, by simp, fun i ↦ ?_⟩
    fin_cases i
    exact huv
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, p, hn, hp0, hplast, hstep⟩
    refine ⟨n + 1, Fin.snoc (n := n + 1) p c, by omega, ?_, by simp, fun i ↦ ?_⟩
    · simpa [Fin.snoc_zero] using hp0
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.succ_last, hplast, hbc]
      · have h : j.castSucc.succ = j.succ.castSucc := rfl
        rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep j

/-- Existence of a positive-length path in $\mathcal{R}$ from $u$ to $v$ is equivalent to
`Relation.TransGen R u v`. -/
theorem relPaths_nonempty_iff_transGen (R : Ω → Ω → Prop) (u v : Ω) :
    (relPaths R u v).Nonempty ↔ Relation.TransGen R u v := by
  constructor
  · rintro ⟨⟨n, p⟩, hn, hp⟩
    exact transGen_of_isRelPath hn hp
  · intro h
    rcases exists_isRelPath_of_transGen h with ⟨n, p, hn, hp⟩
    exact ⟨⟨n, p⟩, hn, hp⟩

/-- A subset $D \subseteq \Omega$ is $\mathcal{R}$-connected if for every $r, s \in D$, there exists
a positive-length path in $\mathcal{R}$ connecting $r$ to $s$. -/
def IsRelConnected (R : Ω → Ω → Prop) (D : Set Ω) : Prop :=
  ∀ ⦃r s : Ω⦄, r ∈ D → s ∈ D → (relPaths R r s).Nonempty

/-- Definitional unfolding of `IsRelConnected`. -/
lemma isRelConnected_def (R : Ω → Ω → Prop) (D : Set Ω) :
    IsRelConnected R D = ∀ ⦃r s : Ω⦄, r ∈ D → s ∈ D → (relPaths R r s).Nonempty := rfl

/-- Unfolding equivalence for `IsRelConnected`. -/
@[simp, grind =]
theorem isRelConnected_iff (R : Ω → Ω → Prop) (D : Set Ω) :
    IsRelConnected R D ↔ ∀ ⦃r s : Ω⦄, r ∈ D → s ∈ D → (relPaths R r s).Nonempty :=
  Iff.rfl

/-- Characterization of $\mathcal{R}$-connectedness in terms of `Relation.TransGen`. -/
theorem isRelConnected_iff_transGen (R : Ω → Ω → Prop) (D : Set Ω) :
    IsRelConnected R D ↔ ∀ ⦃r s : Ω⦄, r ∈ D → s ∈ D → Relation.TransGen R r s := by
  simp only [isRelConnected_iff, relPaths_nonempty_iff_transGen]

/-- The set $\Omega(S; \mathcal{R}) := \{u \in \Omega \mid (u, S u) \in \mathcal{R}\}$ of points
related to their $S$-images. -/
def relSelfSet (S : Ω → Ω) (R : Ω → Ω → Prop) : Set Ω :=
  {u : Ω | R u (S u)}

/-- Definitional unfolding of `relSelfSet`. -/
lemma relSelfSet_def (S : Ω → Ω) (R : Ω → Ω → Prop) :
    relSelfSet S R = {u : Ω | R u (S u)} := rfl

/-- Membership characterization for `relSelfSet`. -/
@[simp, grind =]
theorem mem_relSelfSet (S : Ω → Ω) (R : Ω → Ω → Prop) (u : Ω) :
    u ∈ relSelfSet S R ↔ R u (S u) :=
  Iff.rfl

/-- The set $F(S)$ of all fixed points of a self-map $S : \Omega \to \Omega$. -/
def fixedPointSet (S : Ω → Ω) : Set Ω :=
  Function.fixedPoints S

/-- Definitional unfolding of `fixedPointSet`. -/
lemma fixedPointSet_def (S : Ω → Ω) : fixedPointSet S = Function.fixedPoints S := rfl

/-- Membership characterization for `fixedPointSet`. -/
@[simp, grind =]
theorem mem_fixedPointSet (S : Ω → Ω) (u : Ω) : u ∈ fixedPointSet S ↔ S u = u :=
  Iff.rfl

end RelationNotions

section GMetricNotions

variable {Ω : Type*}

/-- Global $g$-metric conditions (g1)–(g3) for $g : \Omega \times \Omega \to \mathbb{R}$:
(g1) $g(r, u) = 0 \implies r = u$,
(g2) $|g(r, u)| = |g(u, r)|$, and
(g3) $|g(r, u)| \le |g(r, t)| + |g(t, u)|$ for all $r, u, t \in \Omega$. -/
def IsGMetricCond (g : Ω × Ω → ℝ) : Prop :=
  (∀ r u : Ω, g (r, u) = 0 → r = u) ∧
    (∀ r u : Ω, |g (r, u)| = |g (u, r)|) ∧
    (∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)

/-- Definitional unfolding of `IsGMetricCond`. -/
lemma isGMetricCond_def (g : Ω × Ω → ℝ) :
    IsGMetricCond g =
      ((∀ r u : Ω, g (r, u) = 0 → r = u) ∧
        (∀ r u : Ω, |g (r, u)| = |g (u, r)|) ∧
        (∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)) := rfl

/-- Unfolding equivalence for `IsGMetricCond`. -/
@[simp, grind =]
theorem isGMetricCond_iff (g : Ω × Ω → ℝ) :
    IsGMetricCond g ↔
      (∀ r u : Ω, g (r, u) = 0 → r = u) ∧
        (∀ r u : Ω, |g (r, u)| = |g (u, r)|) ∧
        (∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|) :=
  Iff.rfl

/-- Relation-restricted $g$-metric conditions where (g1)–(g3) are required only for triples
$(r, u, t) \in \Omega^3$ satisfying $(r, u) \in \mathcal{R}$ and $(t, u) \in \mathcal{R}$. -/
def IsRelRestrictedGCond (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) : Prop :=
  (∀ r u t : Ω, R r u → R t u → g (r, u) = 0 → r = u) ∧
    (∀ r u t : Ω, R r u → R t u → |g (r, u)| = |g (u, r)|) ∧
    (∀ r u t : Ω, R r u → R t u → |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)

/-- Definitional unfolding of `IsRelRestrictedGCond`. -/
lemma isRelRestrictedGCond_def (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) :
    IsRelRestrictedGCond R g =
      ((∀ r u t : Ω, R r u → R t u → g (r, u) = 0 → r = u) ∧
        (∀ r u t : Ω, R r u → R t u → |g (r, u)| = |g (u, r)|) ∧
        (∀ r u t : Ω, R r u → R t u → |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)) := rfl

/-- Unfolding equivalence for `IsRelRestrictedGCond`. -/
@[simp, grind =]
theorem isRelRestrictedGCond_iff (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) :
    IsRelRestrictedGCond R g ↔
      (∀ r u t : Ω, R r u → R t u → g (r, u) = 0 → r = u) ∧
        (∀ r u t : Ω, R r u → R t u → |g (r, u)| = |g (u, r)|) ∧
        (∀ r u t : Ω, R r u → R t u → |g (r, u)| ≤ |g (r, t)| + |g (t, u)|) :=
  Iff.rfl

/-- Global $g$-metric conditions imply the relation-restricted $g$-metric conditions. -/
theorem IsGMetricCond.isRelRestrictedGCond {g : Ω × Ω → ℝ} (hg : IsGMetricCond g)
    (R : Ω → Ω → Prop) : IsRelRestrictedGCond R g :=
  ⟨fun r u _ _ _ h ↦ hg.1 r u h,
    fun r u _ _ _ ↦ hg.2.1 r u,
    fun r u t _ _ ↦ hg.2.2 r u t⟩

/-- A sequence $\{\mu_n\}$ in $\Omega$ is $g$-convergent to $\mu \in \Omega$ if
$\lim_{n \to \infty} |g(\mu_n, \mu)| = 0$. -/
def IsGConvergent (g : Ω × Ω → ℝ) (μ : ℕ → Ω) (x : Ω) : Prop :=
  Tendsto (fun n ↦ |g (μ n, x)|) atTop (nhds 0)

/-- Definitional unfolding of `IsGConvergent`. -/
lemma isGConvergent_def (g : Ω × Ω → ℝ) (μ : ℕ → Ω) (x : Ω) :
    IsGConvergent g μ x = Tendsto (fun n ↦ |g (μ n, x)|) atTop (nhds 0) := rfl

/-- Unfolding equivalence for `IsGConvergent`. -/
@[simp, grind =]
theorem isGConvergent_iff (g : Ω × Ω → ℝ) (μ : ℕ → Ω) (x : Ω) :
    IsGConvergent g μ x ↔ Tendsto (fun n ↦ |g (μ n, x)|) atTop (nhds 0) :=
  Iff.rfl

/-- Every subsequence of a $g$-convergent sequence is $g$-convergent to the same limit. -/
theorem IsGConvergent.subseq {g : Ω × Ω → ℝ} {μ : ℕ → Ω} {x : Ω}
    (hμ : IsGConvergent g μ x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsGConvergent g (μ ∘ φ) x :=
  hμ.comp hφ.tendsto_atTop

/-- A sequence $\{\mu_n\}$ in $\Omega$ is $g$-Cauchy if
$\lim_{m, n \to \infty} |g(\mu_n, \mu_m)| = 0$. -/
def IsGCauchy (g : Ω × Ω → ℝ) (μ : ℕ → Ω) : Prop :=
  Tendsto (fun p : ℕ × ℕ ↦ |g (μ p.2, μ p.1)|) atTop (nhds 0)

/-- Definitional unfolding of `IsGCauchy`. -/
lemma isGCauchy_def (g : Ω × Ω → ℝ) (μ : ℕ → Ω) :
    IsGCauchy g μ = Tendsto (fun p : ℕ × ℕ ↦ |g (μ p.2, μ p.1)|) atTop (nhds 0) := rfl

/-- Unfolding equivalence for `IsGCauchy`. -/
@[simp, grind =]
theorem isGCauchy_iff (g : Ω × Ω → ℝ) (μ : ℕ → Ω) :
    IsGCauchy g μ ↔ Tendsto (fun p : ℕ × ℕ ↦ |g (μ p.2, μ p.1)|) atTop (nhds 0) :=
  Iff.rfl

/-- Epsilon-N characterization of `IsGCauchy`. -/
theorem isGCauchy_iff_forall_lt (g : Ω × Ω → ℝ) (μ : ℕ → Ω) :
    IsGCauchy g μ ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |g (μ n, μ m)| < ε := by
  rw [isGCauchy_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨⟨N₁, N₂⟩, hN⟩
    refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
    have hmn := hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
    simpa [Real.dist_eq] using hmn
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    simpa [Real.dist_eq] using hN p.1 p.2 hp.1 hp.2

/-- A space $\Omega$ is $g$-complete if every $g$-Cauchy sequence in $\Omega$ is $g$-convergent
to some point in $\Omega$. -/
def IsGComplete (g : Ω × Ω → ℝ) : Prop :=
  ∀ μ : ℕ → Ω, IsGCauchy g μ → ∃ x : Ω, IsGConvergent g μ x

/-- Definitional unfolding of `IsGComplete`. -/
lemma isGComplete_def (g : Ω × Ω → ℝ) :
    IsGComplete g = ∀ μ : ℕ → Ω, IsGCauchy g μ → ∃ x : Ω, IsGConvergent g μ x := rfl

/-- Unfolding equivalence for `IsGComplete`. -/
@[simp, grind =]
theorem isGComplete_iff (g : Ω × Ω → ℝ) :
    IsGComplete g ↔ ∀ μ : ℕ → Ω, IsGCauchy g μ → ∃ x : Ω, IsGConvergent g μ x :=
  Iff.rfl

/-- A self-map $S : \Omega \to \Omega$ is $g$-$\mathcal{R}$-continuous at $r \in \Omega$ if for
any $\mathcal{R}$-preserving sequence $\{r_n\}$ that is $g$-convergent to $r$, the image sequence
$\{S(r_n)\}$ is $g$-convergent to $S(r)$. -/
def IsGRelContinuousAt (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) (r : Ω) : Prop :=
  ∀ μ : ℕ → Ω, IsRelPreserving R μ → IsGConvergent g μ r →
    IsGConvergent g (fun n ↦ S (μ n)) (S r)

/-- Definitional unfolding of `IsGRelContinuousAt`. -/
lemma isGRelContinuousAt_def (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) (r : Ω) :
    IsGRelContinuousAt R g S r =
      (∀ μ : ℕ → Ω, IsRelPreserving R μ → IsGConvergent g μ r →
        IsGConvergent g (fun n ↦ S (μ n)) (S r)) := rfl

/-- Unfolding equivalence for `IsGRelContinuousAt`. -/
@[simp, grind =]
theorem isGRelContinuousAt_iff (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) (r : Ω) :
    IsGRelContinuousAt R g S r ↔
      ∀ μ : ℕ → Ω, IsRelPreserving R μ → IsGConvergent g μ r →
        IsGConvergent g (fun n ↦ S (μ n)) (S r) :=
  Iff.rfl

/-- A self-map $S : \Omega \to \Omega$ is $g$-$\mathcal{R}$-continuous if it is
$g$-$\mathcal{R}$-continuous at every point $r \in \Omega$. -/
def IsGRelContinuous (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) : Prop :=
  ∀ r : Ω, IsGRelContinuousAt R g S r

/-- Definitional unfolding of `IsGRelContinuous`. -/
lemma isGRelContinuous_def (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) :
    IsGRelContinuous R g S = ∀ r : Ω, IsGRelContinuousAt R g S r := rfl

/-- Unfolding equivalence for `IsGRelContinuous`. -/
@[simp, grind =]
theorem isGRelContinuous_iff (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) :
    IsGRelContinuous R g S ↔ ∀ r : Ω, IsGRelContinuousAt R g S r :=
  Iff.rfl

/-- A binary relation $\mathcal{R}$ on $\Omega$ is $g$-self-closed if for any
$\mathcal{R}$-preserving sequence $\{r_n\}$ that is $g$-convergent to $r \in \Omega$, there exists
a subsequence $\{r_{n_l}\}$ with $(r_{n_l}, r) \in \mathcal{R}$ for all $l \in \mathbb{N}_0$. -/
def IsGSelfClosed (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) : Prop :=
  ∀ (μ : ℕ → Ω) (r : Ω), IsRelPreserving R μ → IsGConvergent g μ r →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l : ℕ, R (μ (φ l)) r

/-- Definitional unfolding of `IsGSelfClosed`. -/
lemma isGSelfClosed_def (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) :
    IsGSelfClosed R g =
      ∀ (μ : ℕ → Ω) (r : Ω), IsRelPreserving R μ → IsGConvergent g μ r →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l : ℕ, R (μ (φ l)) r := rfl

/-- Unfolding equivalence for `IsGSelfClosed`. -/
@[simp, grind =]
theorem isGSelfClosed_iff (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) :
    IsGSelfClosed R g ↔
      ∀ (μ : ℕ → Ω) (r : Ω), IsRelPreserving R μ → IsGConvergent g μ r →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l : ℕ, R (μ (φ l)) r :=
  Iff.rfl

/-- A space $\Omega$ is $g$-$\mathcal{R}$-complete if every $\mathcal{R}$-preserving $g$-Cauchy
sequence in $\Omega$ is $g$-convergent to some point in $\Omega$. -/
def IsGRelComplete (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) : Prop :=
  ∀ μ : ℕ → Ω, IsRelPreserving R μ → IsGCauchy g μ → ∃ x : Ω, IsGConvergent g μ x

/-- Definitional unfolding of `IsGRelComplete`. -/
lemma isGRelComplete_def (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) :
    IsGRelComplete R g =
      ∀ μ : ℕ → Ω, IsRelPreserving R μ → IsGCauchy g μ → ∃ x : Ω, IsGConvergent g μ x := rfl

/-- Unfolding equivalence for `IsGRelComplete`. -/
@[simp, grind =]
theorem isGRelComplete_iff (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) :
    IsGRelComplete R g ↔
      ∀ μ : ℕ → Ω, IsRelPreserving R μ → IsGCauchy g μ → ∃ x : Ω, IsGConvergent g μ x :=
  Iff.rfl

/-- Every $g$-complete space is $g$-$\mathcal{R}$-complete for every binary relation
$\mathcal{R}$. -/
theorem IsGComplete.isGRelComplete {g : Ω × Ω → ℝ} (hg : IsGComplete g) (R : Ω → Ω → Prop) :
    IsGRelComplete R g :=
  fun μ _ hμ ↦ hg μ hμ

/-- A self-map $S : \Omega \to \Omega$ is a topologically $\mathcal{R}$-preserving contraction
with respect to $g$ if there exists $\alpha \in (0, 1)$ such that
$|g(S \mu_1, S \mu_2)| \le \alpha |g(\mu_1, \mu_2)|$ for all $\mu_1, \mu_2 \in \Omega$ with
$(\mu_1, \mu_2) \in \mathcal{R}$. -/
def IsTopRelContraction (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    ∀ ⦃μ₁ μ₂ : Ω⦄, R μ₁ μ₂ → |g (S μ₁, S μ₂)| ≤ α * |g (μ₁, μ₂)|

/-- Definitional unfolding of `IsTopRelContraction`. -/
lemma isTopRelContraction_def (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) :
    IsTopRelContraction R g S =
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        ∀ ⦃μ₁ μ₂ : Ω⦄, R μ₁ μ₂ → |g (S μ₁, S μ₂)| ≤ α * |g (μ₁, μ₂)|) := rfl

/-- Unfolding equivalence for `IsTopRelContraction`. -/
@[simp, grind =]
theorem isTopRelContraction_iff (R : Ω → Ω → Prop) (g : Ω × Ω → ℝ) (S : Ω → Ω) :
    IsTopRelContraction R g S ↔
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        ∀ ⦃μ₁ μ₂ : Ω⦄, R μ₁ μ₂ → |g (S μ₁, S μ₂)| ≤ α * |g (μ₁, μ₂)| :=
  Iff.rfl

/-- A self-map $U : \Omega \to \Omega$ is a topologically Banach contraction with respect to $g$
if there exists $\alpha \in (0, 1)$ such that $|g(U \mu_1, U \mu_2)| \le \alpha |g(\mu_1, \mu_2)|$
for all $\mu_1, \mu_2 \in \Omega$. -/
def IsTopBanachContraction (g : Ω × Ω → ℝ) (U : Ω → Ω) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ μ₁ μ₂ : Ω, |g (U μ₁, U μ₂)| ≤ α * |g (μ₁, μ₂)|

/-- Definitional unfolding of `IsTopBanachContraction`. -/
lemma isTopBanachContraction_def (g : Ω × Ω → ℝ) (U : Ω → Ω) :
    IsTopBanachContraction g U =
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ μ₁ μ₂ : Ω, |g (U μ₁, U μ₂)| ≤ α * |g (μ₁, μ₂)| := rfl

/-- Unfolding equivalence for `IsTopBanachContraction`. -/
@[simp, grind =]
theorem isTopBanachContraction_iff (g : Ω × Ω → ℝ) (U : Ω → Ω) :
    IsTopBanachContraction g U ↔
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ μ₁ μ₂ : Ω, |g (U μ₁, U μ₂)| ≤ α * |g (μ₁, μ₂)| :=
  Iff.rfl

/-- Topologically Banach contractions coincide with topologically $\mathcal{R}$-preserving
contractions for the universal relation $\mathcal{R} = \top$. -/
theorem isTopBanachContraction_iff_univ (g : Ω × Ω → ℝ) (U : Ω → Ω) :
    IsTopBanachContraction g U ↔ IsTopRelContraction (fun _ _ ↦ True) g U := by
  simp only [isTopBanachContraction_iff, isTopRelContraction_iff]
  exact ⟨fun ⟨α, h0, h1, h⟩ ↦ ⟨α, h0, h1, fun μ₁ μ₂ _ ↦ h μ₁ μ₂⟩,
    fun ⟨α, h0, h1, h⟩ ↦ ⟨α, h0, h1, fun μ₁ μ₂ ↦ h trivial⟩⟩

end GMetricNotions

section MetricBridges

variable {Ω : Type*} [MetricSpace Ω]

/-- On any metric space, $g(x, y) = \mathrm{dist}(x, y)$ satisfies the global $g$-metric
conditions (g1)–(g3). -/
theorem isGMetricCond_dist : IsGMetricCond (fun p : Ω × Ω ↦ dist p.1 p.2) := by
  refine ⟨fun r u h ↦ dist_eq_zero.mp h, fun r u ↦ ?_, fun r u t ↦ ?_⟩
  · simp [dist_comm]
  · simp only [abs_of_nonneg dist_nonneg]
    exact dist_triangle r t u

/-- On any metric space, $g$-convergence with respect to `dist` coincides with topological
convergence `Tendsto μ atTop (nhds x)`. -/
theorem isGConvergent_dist_iff (μ : ℕ → Ω) (x : Ω) :
    IsGConvergent (fun p : Ω × Ω ↦ dist p.1 p.2) μ x ↔ Tendsto μ atTop (nhds x) := by
  rw [isGConvergent_iff, tendsto_iff_dist_tendsto_zero (f := μ)]
  simp only [abs_of_nonneg dist_nonneg]

/-- On any metric space, $g$-Cauchy with respect to `dist` coincides with `CauchySeq μ`. -/
theorem isGCauchy_dist_iff (μ : ℕ → Ω) :
    IsGCauchy (fun p : Ω × Ω ↦ dist p.1 p.2) μ ↔ CauchySeq μ := by
  rw [isGCauchy_iff_forall_lt, Metric.cauchySeq_iff]
  simp only [abs_of_nonneg dist_nonneg]
  exact ⟨fun h ε hε ↦ by rcases h ε hε with ⟨N, hN⟩; exact ⟨N, fun m hm n hn ↦ hN n m hn hm⟩,
    fun h ε hε ↦ by rcases h ε hε with ⟨N, hN⟩; exact ⟨N, fun m n hm hn ↦ hN n hn m hm⟩⟩

/-- On any metric space, $g$-completeness with respect to `dist` coincides with
`CompleteSpace Ω`. -/
theorem isGComplete_dist_iff :
    IsGComplete (fun p : Ω × Ω ↦ dist p.1 p.2) ↔ CompleteSpace Ω := by
  rw [isGComplete_iff]
  simp only [isGCauchy_dist_iff, isGConvergent_dist_iff]
  exact ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto h,
    fun h μ hμ ↦ cauchySeq_tendsto_of_complete hμ⟩

/-- Every continuous self-map on a metric space is $d$-$\mathcal{R}$-continuous for every binary
relation $\mathcal{R}$. -/
theorem isGRelContinuous_dist_of_continuous {R : Ω → Ω → Prop} {S : Ω → Ω}
    (hS : Continuous S) :
    IsGRelContinuous R (fun p : Ω × Ω ↦ dist p.1 p.2) S := by
  intro r μ _ hμ
  rw [isGConvergent_dist_iff] at hμ ⊢
  exact (hS.tendsto r).comp hμ

end MetricBridges

end Papers.arxiv_2509_10497
