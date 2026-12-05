module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Dinh, M. A. Goberna, D. H. Long, and
M. Volle, "Robust generalized S-Procedure", arXiv:2512.22561 (v1),
https://arxiv.org/abs/2512.22561. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2512.22561/README.md.
-/

public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Definitions for the Robust Generalized $S$-Procedure

Foundational definitions and definitional API lemmas for N. Dinh, M. A. Goberna, D. H. Long, and
M. Volle, *Robust generalized S-Procedure*, `arXiv:2512.22561v1`.

## Main declarations

- Epigraphs, effective domains, cones, and relative closedness (Section 2):
  `Papers.«arxiv-2512.22561».realEpigraph`, `Papers.«arxiv-2512.22561».effectiveDomain`,
  `Papers.«arxiv-2512.22561».epigraphProj`, `Papers.«arxiv-2512.22561».posCone`,
  `Papers.«arxiv-2512.22561».nonnegCone`, `Papers.«arxiv-2512.22561».IsClosedRegarding`,
  `Papers.«arxiv-2512.22561».IsClosedConvexRegarding`.
- Deterministic and robust $S$-procedure statements and validity (Section 1):
  `Papers.«arxiv-2512.22561».StmtDetA`, `Papers.«arxiv-2512.22561».StmtDetB`,
  `Papers.«arxiv-2512.22561».IsValidSProcedure`, `Papers.«arxiv-2512.22561».StmtRobA`,
  `Papers.«arxiv-2512.22561».StmtRobB`, `Papers.«arxiv-2512.22561».IsValidRobustSProcedure`.
- Weak*-dual pairings, Legendre–Fenchel conjugates, and robust dual functionals (Section 3):
  `Papers.«arxiv-2512.22561».weakDualPairing`, `Papers.«arxiv-2512.22561».prodWeakDualPairing`,
  `Papers.«arxiv-2512.22561».primalConjugate`, `Papers.«arxiv-2512.22561».dualConjugate`,
  `Papers.«arxiv-2512.22561».primalBiconjugate`,
  `Papers.«arxiv-2512.22561».rockafellianConjugate`,
  `Papers.«arxiv-2512.22561».rockafellianBiconjugate`,
  `Papers.«arxiv-2512.22561».robustPrimalObj`, `Papers.«arxiv-2512.22561».robustDualObj`,
  `Papers.«arxiv-2512.22561».conjEpigraphProj`, `Papers.«arxiv-2512.22561».detConjEpigraphProj`.
- Class $\Gamma(X)$, real graphs, and right-hand-side $S$-procedures (Sections 1 and 4):
  `Papers.«arxiv-2512.22561».IsProperConvexLsc`, `Papers.«arxiv-2512.22561».realGraph`,
  `Papers.«arxiv-2512.22561».StmtRobAh`, `Papers.«arxiv-2512.22561».StmtRobBh`,
  `Papers.«arxiv-2512.22561».StmtRobBhPrimal`,
  `Papers.«arxiv-2512.22561».IsValidRobustSProcedureRHS`,
  `Papers.«arxiv-2512.22561».StmtDetAh`, `Papers.«arxiv-2512.22561».StmtDetBh`,
  `Papers.«arxiv-2512.22561».IsValidSProcedureRHS`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

/-! ### Epigraphs, effective domains, and projected epigraphs -/

section Epigraph

variable {Z X Y : Type*}

/-- The real epigraph $\mathrm{epi}\,G = \{(z, r) \in Z \times \mathbb{R} : G(z) \le r\}$ of an
extended-real-valued function $G \colon Z \to \overline{\mathbb{R}}$. -/
def realEpigraph (G : Z → EReal) : Set (Z × ℝ) :=
  {p : Z × ℝ | G p.1 ≤ (p.2 : EReal)}

theorem realEpigraph_def (G : Z → EReal) :
    realEpigraph G = {p : Z × ℝ | G p.1 ≤ (p.2 : EReal)} := (rfl)

@[simp, grind =]
theorem mem_realEpigraph_iff {G : Z → EReal} {p : Z × ℝ} :
    p ∈ realEpigraph G ↔ G p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- The effective domain $\mathrm{dom}\,G = \{z \in Z : G(z) < +\infty\}$ of an
extended-real-valued function $G \colon Z \to \overline{\mathbb{R}}$. -/
def effectiveDomain (G : Z → EReal) : Set Z :=
  {z : Z | G z < ⊤}

theorem effectiveDomain_def (G : Z → EReal) :
    effectiveDomain G = {z : Z | G z < ⊤} := (rfl)

@[simp, grind =]
theorem mem_effectiveDomain_iff {G : Z → EReal} {z : Z} :
    z ∈ effectiveDomain G ↔ G z < ⊤ := Iff.rfl

/-- The projected epigraph $\mathcal{G} = \{(y, r) \in Y \times \mathbb{R} : \exists x \in X,\;
G(x, y) \le r\}$ of a Rockafellian $G \colon X \times Y \to \overline{\mathbb{R}}$. -/
def epigraphProj (G : X × Y → EReal) : Set (Y × ℝ) :=
  {p : Y × ℝ | ∃ x : X, G (x, p.1) ≤ (p.2 : EReal)}

theorem epigraphProj_def (G : X × Y → EReal) :
    epigraphProj G = {p : Y × ℝ | ∃ x : X, G (x, p.1) ≤ (p.2 : EReal)} := (rfl)

@[simp, grind =]
theorem mem_epigraphProj_iff {G : X × Y → EReal} {p : Y × ℝ} :
    p ∈ epigraphProj G ↔ ∃ x : X, G (x, p.1) ≤ (p.2 : EReal) := Iff.rfl

end Epigraph

/-! ### Positive and nonnegative cone scalings -/

section ConesSMul

variable {E : Type*} [SMul ℝ E]

/-- The strict positive cone scaling $\mathbb{R}_+^\ast C = \{\theta c : \theta > 0,\; c \in C\}$
of a subset $C \subseteq E$. -/
def posCone (C : Set E) : Set E :=
  {z : E | ∃ θ : ℝ, 0 < θ ∧ ∃ c ∈ C, θ • c = z}

/-- The nonnegative cone scaling $\mathbb{R}_+ C = \{\theta c : \theta \ge 0,\; c \in C\}$ of a
subset $C \subseteq E$. -/
def nonnegCone (C : Set E) : Set E :=
  {z : E | ∃ θ : ℝ, 0 ≤ θ ∧ ∃ c ∈ C, θ • c = z}

theorem posCone_def (C : Set E) :
    posCone C = {z : E | ∃ θ : ℝ, 0 < θ ∧ ∃ c ∈ C, θ • c = z} := (rfl)

theorem nonnegCone_def (C : Set E) :
    nonnegCone C = {z : E | ∃ θ : ℝ, 0 ≤ θ ∧ ∃ c ∈ C, θ • c = z} := (rfl)

@[simp, grind =]
theorem mem_posCone_iff {C : Set E} {z : E} :
    z ∈ posCone C ↔ ∃ θ : ℝ, 0 < θ ∧ ∃ c ∈ C, θ • c = z := Iff.rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {C : Set E} {z : E} :
    z ∈ nonnegCone C ↔ ∃ θ : ℝ, 0 ≤ θ ∧ ∃ c ∈ C, θ • c = z := Iff.rfl

end ConesSMul

/-! ### Relative closedness and closed-convexity ("regarding" a set) -/

section ClosedRegarding

variable {α : Type*} [TopologicalSpace α]

/-- A set $C$ is *closed regarding* $D$ if $\overline{C} \cap D = C \cap D$. -/
def IsClosedRegarding (C D : Set α) : Prop :=
  closure C ∩ D = C ∩ D

theorem isClosedRegarding_def (C D : Set α) :
    IsClosedRegarding C D = (closure C ∩ D = C ∩ D) := (rfl)

theorem isClosedRegarding_iff {C D : Set α} :
    IsClosedRegarding C D ↔ closure C ∩ D = C ∩ D := Iff.rfl

end ClosedRegarding

section ClosedConvexRegarding

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A set $C \subseteq E$ is *closed convex regarding* $D$ if
$\overline{\mathrm{co}}\,C \cap D = C \cap D$. -/
def IsClosedConvexRegarding (C D : Set E) : Prop :=
  closure (convexHull ℝ C) ∩ D = C ∩ D

theorem isClosedConvexRegarding_def (C D : Set E) :
    IsClosedConvexRegarding C D = (closure (convexHull ℝ C) ∩ D = C ∩ D) := (rfl)

theorem isClosedConvexRegarding_iff {C D : Set E} :
    IsClosedConvexRegarding C D ↔ closure (convexHull ℝ C) ∩ D = C ∩ D := Iff.rfl

end ClosedConvexRegarding

/-! ### Deterministic and robust $S$-procedure statements and validity -/

section SProcedurePrimal

variable {U X Y : Type*} [Zero Y]

/-- Statement $(\mathbb{A})$ for a Rockafellian $F \colon X \times Y \to \overline{\mathbb{R}}$:
$F(x, 0_Y) \ge 0$ for all $x \in X$. -/
def StmtDetA (F : X × Y → EReal) : Prop :=
  ∀ x : X, (0 : EReal) ≤ F (x, 0)

theorem stmtDetA_def (F : X × Y → EReal) :
    StmtDetA F = (∀ x : X, (0 : EReal) ≤ F (x, 0)) := (rfl)

theorem stmtDetA_iff {F : X × Y → EReal} :
    StmtDetA F ↔ ∀ x : X, (0 : EReal) ≤ F (x, 0) := Iff.rfl

/-- Statement $(\mathfrak{A})$ for an uncertain family $F_u \colon X \times Y \to
\overline{\mathbb{R}}$ ($u \in U$): $\sup_{u \in U} F_u(x, 0_Y) \ge 0$ for all $x \in X$. -/
def StmtRobA (F : U → X × Y → EReal) : Prop :=
  ∀ x : X, (0 : EReal) ≤ ⨆ u : U, F u (x, 0)

theorem stmtRobA_def (F : U → X × Y → EReal) :
    StmtRobA F = (∀ x : X, (0 : EReal) ≤ ⨆ u : U, F u (x, 0)) := (rfl)

theorem stmtRobA_iff {F : U → X × Y → EReal} :
    StmtRobA F ↔ ∀ x : X, (0 : EReal) ≤ ⨆ u : U, F u (x, 0) := Iff.rfl

end SProcedurePrimal

section SProcedureDual

variable {U X Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Statement $(\mathbb{B})$ for a Rockafellian $F \colon X \times Y \to \overline{\mathbb{R}}$:
there exists $\bar{\lambda} \in Y^\ast$ such that $F(x, y) + \langle \bar{\lambda}, y \rangle \ge
0$ for all $(x, y) \in X \times Y$. -/
def StmtDetB (F : X × Y → EReal) : Prop :=
  ∃ l : WeakDual ℝ Y, ∀ (x : X) (y : Y), (0 : EReal) ≤ F (x, y) + (l y : EReal)

theorem stmtDetB_def (F : X × Y → EReal) :
    StmtDetB F =
      (∃ l : WeakDual ℝ Y, ∀ (x : X) (y : Y), (0 : EReal) ≤ F (x, y) + (l y : EReal)) := (rfl)

theorem stmtDetB_iff {F : X × Y → EReal} :
    StmtDetB F ↔
      ∃ l : WeakDual ℝ Y, ∀ (x : X) (y : Y), (0 : EReal) ≤ F (x, y) + (l y : EReal) := Iff.rfl

/-- Validity of the deterministic $S_F$-procedure: $(\mathbb{A}) \Longleftrightarrow
(\mathbb{B})$. -/
def IsValidSProcedure (F : X × Y → EReal) : Prop :=
  StmtDetA F ↔ StmtDetB F

theorem isValidSProcedure_def (F : X × Y → EReal) :
    IsValidSProcedure F = (StmtDetA F ↔ StmtDetB F) := (rfl)

theorem isValidSProcedure_iff {F : X × Y → EReal} :
    IsValidSProcedure F ↔ (StmtDetA F ↔ StmtDetB F) := Iff.rfl

/-- Statement $(\mathfrak{B})$ for an uncertain family $F_u \colon X \times Y \to
\overline{\mathbb{R}}$ ($u \in U$): there exists $(\bar{u}, \bar{\lambda}) \in U \times Y^\ast$
such that $F_{\bar{u}}(x, y) + \langle \bar{\lambda}, y \rangle \ge 0$ for all $(x, y) \in X
\times Y$. -/
def StmtRobB (F : U → X × Y → EReal) : Prop :=
  ∃ (u : U) (l : WeakDual ℝ Y), ∀ (x : X) (y : Y), (0 : EReal) ≤ F u (x, y) + (l y : EReal)

theorem stmtRobB_def (F : U → X × Y → EReal) :
    StmtRobB F =
      (∃ (u : U) (l : WeakDual ℝ Y),
        ∀ (x : X) (y : Y), (0 : EReal) ≤ F u (x, y) + (l y : EReal)) := (rfl)

theorem stmtRobB_iff {F : U → X × Y → EReal} :
    StmtRobB F ↔
      ∃ (u : U) (l : WeakDual ℝ Y),
        ∀ (x : X) (y : Y), (0 : EReal) ≤ F u (x, y) + (l y : EReal) := Iff.rfl

/-- Validity of the robust $S_{\{F_u\}_{u \in U}}$-procedure: $(\mathfrak{A}) \Longleftrightarrow
(\mathfrak{B})$. -/
def IsValidRobustSProcedure (F : U → X × Y → EReal) : Prop :=
  StmtRobA F ↔ StmtRobB F

theorem isValidRobustSProcedure_def (F : U → X × Y → EReal) :
    IsValidRobustSProcedure F = (StmtRobA F ↔ StmtRobB F) := (rfl)

theorem isValidRobustSProcedure_iff {F : U → X × Y → EReal} :
    IsValidRobustSProcedure F ↔ (StmtRobA F ↔ StmtRobB F) := Iff.rfl

end SProcedureDual

/-! ### Weak*-dual pairings and Legendre–Fenchel conjugates -/

section Pairings

/-- The canonical bilinear duality pairing $(x, x') \mapsto x'(x)$ between a real topological
module $E$ and its weak*-equipped continuous dual `WeakDual ℝ E`. -/
def weakDualPairing (E : Type*) [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] :
    E →ₗ[ℝ] WeakDual ℝ E →ₗ[ℝ] ℝ :=
  ((topDualPairing ℝ E).comp (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap).flip

theorem weakDualPairing_def (E : Type*) [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] :
    weakDualPairing E =
      ((topDualPairing ℝ E).comp
        (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap).flip := (rfl)

@[simp, grind =]
theorem weakDualPairing_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (x : E) (x' : WeakDual ℝ E) : weakDualPairing E x x' = x' x := (rfl)

/-- The canonical product bilinear pairing $((x, y), (x', y')) \mapsto x'(x) + y'(y)$ between
$X \times Y$ and $X^\ast \times Y^\ast$. -/
def prodWeakDualPairing (X Y : Type*) [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] :
    (X × Y) →ₗ[ℝ] (WeakDual ℝ X × WeakDual ℝ Y) →ₗ[ℝ] ℝ :=
  LinearMap.coprod
    (LinearMap.compl₂ (weakDualPairing X) (LinearMap.fst ℝ (WeakDual ℝ X) (WeakDual ℝ Y)))
    (LinearMap.compl₂ (weakDualPairing Y) (LinearMap.snd ℝ (WeakDual ℝ X) (WeakDual ℝ Y)))

theorem prodWeakDualPairing_def (X Y : Type*) [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] :
    prodWeakDualPairing X Y =
      LinearMap.coprod
        (LinearMap.compl₂ (weakDualPairing X) (LinearMap.fst ℝ (WeakDual ℝ X) (WeakDual ℝ Y)))
        (LinearMap.compl₂ (weakDualPairing Y)
          (LinearMap.snd ℝ (WeakDual ℝ X) (WeakDual ℝ Y))) := (rfl)

@[simp, grind =]
theorem prodWeakDualPairing_apply {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] (p : X × Y)
    (q : WeakDual ℝ X × WeakDual ℝ Y) :
    prodWeakDualPairing X Y p q = q.1 p.1 + q.2 p.2 := (rfl)

end Pairings

section PrimalDualConjugates

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- The Fenchel conjugate $f^\ast \colon X^\ast \to \overline{\mathbb{R}}$ of a function
$f \colon X \to \overline{\mathbb{R}}$, given by
$f^\ast(x') = \sup_{x \in X} (\langle x', x \rangle - f(x))$. -/
def primalConjugate (f : X → EReal) : WeakDual ℝ X → EReal :=
  TauCeti.fenchelConjugate (weakDualPairing X) f

theorem primalConjugate_def (f : X → EReal) :
    primalConjugate f = TauCeti.fenchelConjugate (weakDualPairing X) f := (rfl)

theorem primalConjugate_apply (f : X → EReal) (x' : WeakDual ℝ X) :
    primalConjugate f x' = ⨆ x : X, ((x' x : EReal) - f x) := by
  rw [primalConjugate_def, TauCeti.fenchelConjugate_apply]
  rfl

/-- The weak* Fenchel conjugate $g^\ast \colon X \to \overline{\mathbb{R}}$ of a dual function
$g \colon X^\ast \to \overline{\mathbb{R}}$, given by
$g^\ast(x) = \sup_{x' \in X^\ast} (\langle x', x \rangle - g(x'))$. -/
def dualConjugate (g : WeakDual ℝ X → EReal) : X → EReal :=
  TauCeti.fenchelConjugate (weakDualPairing X).flip g

theorem dualConjugate_def (g : WeakDual ℝ X → EReal) :
    dualConjugate g = TauCeti.fenchelConjugate (weakDualPairing X).flip g := (rfl)

theorem dualConjugate_apply (g : WeakDual ℝ X → EReal) (x : X) :
    dualConjugate g x = ⨆ x' : WeakDual ℝ X, ((x' x : EReal) - g x') := by
  rw [dualConjugate_def, TauCeti.fenchelConjugate_apply]
  rfl

/-- The Fenchel biconjugate $f^{\ast\ast} = (f^\ast)^\ast \colon X \to \overline{\mathbb{R}}$ of
$f \colon X \to \overline{\mathbb{R}}$. -/
def primalBiconjugate (f : X → EReal) : X → EReal :=
  dualConjugate (primalConjugate f)

theorem primalBiconjugate_def (f : X → EReal) :
    primalBiconjugate f = dualConjugate (primalConjugate f) := (rfl)

theorem primalBiconjugate_apply (f : X → EReal) (x : X) :
    primalBiconjugate f x = ⨆ x' : WeakDual ℝ X, ((x' x : EReal) - primalConjugate f x') := by
  rw [primalBiconjugate_def, dualConjugate_apply]

end PrimalDualConjugates

section RockafellianConjugates

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The Rockafellian Fenchel conjugate $G^\ast \colon X^\ast \times Y^\ast \to
\overline{\mathbb{R}}$ of $G \colon X \times Y \to \overline{\mathbb{R}}$. -/
def rockafellianConjugate (G : X × Y → EReal) : WeakDual ℝ X × WeakDual ℝ Y → EReal :=
  TauCeti.fenchelConjugate (prodWeakDualPairing X Y) G

theorem rockafellianConjugate_def (G : X × Y → EReal) :
    rockafellianConjugate G = TauCeti.fenchelConjugate (prodWeakDualPairing X Y) G := (rfl)

theorem rockafellianConjugate_apply (G : X × Y → EReal) (q : WeakDual ℝ X × WeakDual ℝ Y) :
    rockafellianConjugate G q = ⨆ p : X × Y, (((q.1 p.1 + q.2 p.2 : ℝ) : EReal) - G p) := by
  rw [rockafellianConjugate_def, TauCeti.fenchelConjugate_apply]
  rfl

/-- The Rockafellian biconjugate $G^{\ast\ast} \colon X \times Y \to \overline{\mathbb{R}}$ of
$G \colon X \times Y \to \overline{\mathbb{R}}$. -/
def rockafellianBiconjugate (G : X × Y → EReal) : X × Y → EReal :=
  TauCeti.fenchelConjugate (prodWeakDualPairing X Y).flip (rockafellianConjugate G)

theorem rockafellianBiconjugate_def (G : X × Y → EReal) :
    rockafellianBiconjugate G =
      TauCeti.fenchelConjugate (prodWeakDualPairing X Y).flip (rockafellianConjugate G) := (rfl)

theorem rockafellianBiconjugate_apply (G : X × Y → EReal) (p : X × Y) :
    rockafellianBiconjugate G p =
      ⨆ q : WeakDual ℝ X × WeakDual ℝ Y,
        (((q.1 p.1 + q.2 p.2 : ℝ) : EReal) - rockafellianConjugate G q) := by
  rw [rockafellianBiconjugate_def, TauCeti.fenchelConjugate_apply]
  rfl

end RockafellianConjugates

/-! ### Section 3 robust dual objects and projected conjugate epigraphs -/

section RobustDualObjects

/-- The robust primal objective $p(x) = \sup_{u \in U} F_u(x, 0_Y)$. -/
def robustPrimalObj {U X Y : Type*} [Zero Y] (F : U → X × Y → EReal) (x : X) : EReal :=
  ⨆ u : U, F u (x, 0)

theorem robustPrimalObj_def {U X Y : Type*} [Zero Y] (F : U → X × Y → EReal) :
    robustPrimalObj F = fun x : X ↦ ⨆ u : U, F u (x, 0) := (rfl)

@[simp, grind =]
theorem robustPrimalObj_apply {U X Y : Type*} [Zero Y] (F : U → X × Y → EReal) (x : X) :
    robustPrimalObj F x = ⨆ u : U, F u (x, 0) := (rfl)

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The robust dual objective $q(x') = \inf_{(u, \mu) \in U \times Y^\ast} (F_u)^\ast(x', \mu)$. -/
def robustDualObj (F : U → X × Y → EReal) (x' : WeakDual ℝ X) : EReal :=
  ⨅ um : U × WeakDual ℝ Y, rockafellianConjugate (F um.1) (x', um.2)

theorem robustDualObj_def (F : U → X × Y → EReal) :
    robustDualObj F =
      fun x' : WeakDual ℝ X ↦
        ⨅ um : U × WeakDual ℝ Y, rockafellianConjugate (F um.1) (x', um.2) := (rfl)

@[simp, grind =]
theorem robustDualObj_apply (F : U → X × Y → EReal) (x' : WeakDual ℝ X) :
    robustDualObj F x' =
      ⨅ um : U × WeakDual ℝ Y, rockafellianConjugate (F um.1) (x', um.2) := (rfl)

/-- The projected conjugate epigraph
$\mathcal{F}^\# = \{(x', s) \in X^\ast \times \mathbb{R} : \exists (u, \mu) \in U \times Y^\ast,\;
(F_u)^\ast(x', \mu) \le s\}$. -/
def conjEpigraphProj (F : U → X × Y → EReal) : Set (WeakDual ℝ X × ℝ) :=
  {p : WeakDual ℝ X × ℝ |
    ∃ (u : U) (μ : WeakDual ℝ Y), rockafellianConjugate (F u) (p.1, μ) ≤ (p.2 : EReal)}

theorem conjEpigraphProj_def (F : U → X × Y → EReal) :
    conjEpigraphProj F =
      {p : WeakDual ℝ X × ℝ |
        ∃ (u : U) (μ : WeakDual ℝ Y),
          rockafellianConjugate (F u) (p.1, μ) ≤ (p.2 : EReal)} := (rfl)

@[simp, grind =]
theorem mem_conjEpigraphProj_iff {F : U → X × Y → EReal} {p : WeakDual ℝ X × ℝ} :
    p ∈ conjEpigraphProj F ↔
      ∃ (u : U) (μ : WeakDual ℝ Y), rockafellianConjugate (F u) (p.1, μ) ≤ (p.2 : EReal) := Iff.rfl

/-- The deterministic projected conjugate epigraph
$\mathcal{F}^\# = \{(x', s) \in X^\ast \times \mathbb{R} : \exists \mu \in Y^\ast,\;
G^\ast(x', \mu) \le s\}$. -/
def detConjEpigraphProj (G : X × Y → EReal) : Set (WeakDual ℝ X × ℝ) :=
  {p : WeakDual ℝ X × ℝ | ∃ μ : WeakDual ℝ Y, rockafellianConjugate G (p.1, μ) ≤ (p.2 : EReal)}

theorem detConjEpigraphProj_def (G : X × Y → EReal) :
    detConjEpigraphProj G =
      {p : WeakDual ℝ X × ℝ |
        ∃ μ : WeakDual ℝ Y, rockafellianConjugate G (p.1, μ) ≤ (p.2 : EReal)} := (rfl)

@[simp, grind =]
theorem mem_detConjEpigraphProj_iff {G : X × Y → EReal} {p : WeakDual ℝ X × ℝ} :
    p ∈ detConjEpigraphProj G ↔
      ∃ μ : WeakDual ℝ Y, rockafellianConjugate G (p.1, μ) ≤ (p.2 : EReal) := Iff.rfl

end RobustDualObjects

/-! ### Proper convex lower-semicontinuous functions $\Gamma(X)$, graphs, and RHS $S$-procedures -/

section ProperConvexLsc

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- Membership in $\Gamma(X)$: $h \colon X \to \overline{\mathbb{R}}$ is proper (not identically
$\top$ and never $\bot$), has convex real epigraph, and is lower semicontinuous. -/
def IsProperConvexLsc (h : X → EReal) : Prop :=
  (∃ x : X, h x ≠ ⊤) ∧ (∀ x : X, h x ≠ ⊥) ∧ Convex ℝ (realEpigraph h) ∧ LowerSemicontinuous h

theorem isProperConvexLsc_def (h : X → EReal) :
    IsProperConvexLsc h =
      ((∃ x : X, h x ≠ ⊤) ∧ (∀ x : X, h x ≠ ⊥) ∧
        Convex ℝ (realEpigraph h) ∧ LowerSemicontinuous h) := (rfl)

theorem isProperConvexLsc_iff {h : X → EReal} :
    IsProperConvexLsc h ↔
      (∃ x : X, h x ≠ ⊤) ∧ (∀ x : X, h x ≠ ⊥) ∧
        Convex ℝ (realEpigraph h) ∧ LowerSemicontinuous h := Iff.rfl

end ProperConvexLsc

section RealGraph

variable {Z : Type*}

/-- The real graph $\mathrm{gph}\,g = \{(z, r) \in Z \times \mathbb{R} : g(z) = r\}$ of an
extended-real-valued function $g \colon Z \to \overline{\mathbb{R}}$. -/
def realGraph (g : Z → EReal) : Set (Z × ℝ) :=
  {p : Z × ℝ | g p.1 = (p.2 : EReal)}

theorem realGraph_def (g : Z → EReal) :
    realGraph g = {p : Z × ℝ | g p.1 = (p.2 : EReal)} := (rfl)

@[simp, grind =]
theorem mem_realGraph_iff {g : Z → EReal} {p : Z × ℝ} :
    p ∈ realGraph g ↔ g p.1 = (p.2 : EReal) := Iff.rfl

end RealGraph

section SProcedureRHSPrimal

variable {U X Y : Type*} [Zero Y]

/-- Statement $(\mathfrak{A}_h)$ for an uncertain family $\{F_u\}_{u \in U}$ and right-hand-side
function $h \colon X \to \overline{\mathbb{R}}$: $\sup_{u \in U} F_u(x, 0_Y) \ge h(x)$ for all
$x \in X$. -/
def StmtRobAh (F : U → X × Y → EReal) (h : X → EReal) : Prop :=
  ∀ x : X, h x ≤ ⨆ u : U, F u (x, 0)

theorem stmtRobAh_def (F : U → X × Y → EReal) (h : X → EReal) :
    StmtRobAh F h = (∀ x : X, h x ≤ ⨆ u : U, F u (x, 0)) := (rfl)

theorem stmtRobAh_iff {F : U → X × Y → EReal} {h : X → EReal} :
    StmtRobAh F h ↔ ∀ x : X, h x ≤ ⨆ u : U, F u (x, 0) := Iff.rfl

/-- Deterministic statement $(\mathbb{A}_h)$ for $G \colon X \times Y \to \overline{\mathbb{R}}$
and $h \colon X \to \overline{\mathbb{R}}$: $G(x, 0_Y) \ge h(x)$ for all $x \in X$. -/
def StmtDetAh (G : X × Y → EReal) (h : X → EReal) : Prop :=
  ∀ x : X, h x ≤ G (x, 0)

theorem stmtDetAh_def (G : X × Y → EReal) (h : X → EReal) :
    StmtDetAh G h = (∀ x : X, h x ≤ G (x, 0)) := (rfl)

theorem stmtDetAh_iff {G : X × Y → EReal} {h : X → EReal} :
    StmtDetAh G h ↔ ∀ x : X, h x ≤ G (x, 0) := Iff.rfl

end SProcedureRHSPrimal

section SProcedureRHSDual

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Statement $(\mathfrak{B}_h)$ in conjugate form: for every $a' \in \mathrm{dom}\,h^\ast$, there
exists $(u, \mu) \in U \times Y^\ast$ such that $(F_u)^\ast(a', \mu) \le h^\ast(a')$. -/
def StmtRobBh (F : U → X × Y → EReal) (h : X → EReal) : Prop :=
  ∀ a' ∈ effectiveDomain (primalConjugate h),
    ∃ (u : U) (μ : WeakDual ℝ Y), rockafellianConjugate (F u) (a', μ) ≤ primalConjugate h a'

theorem stmtRobBh_def (F : U → X × Y → EReal) (h : X → EReal) :
    StmtRobBh F h =
      (∀ a' ∈ effectiveDomain (primalConjugate h),
        ∃ (u : U) (μ : WeakDual ℝ Y),
          rockafellianConjugate (F u) (a', μ) ≤ primalConjugate h a') := (rfl)

theorem stmtRobBh_iff {F : U → X × Y → EReal} {h : X → EReal} :
    StmtRobBh F h ↔
      ∀ a' ∈ effectiveDomain (primalConjugate h),
        ∃ (u : U) (μ : WeakDual ℝ Y),
          rockafellianConjugate (F u) (a', μ) ≤ primalConjugate h a' := Iff.rfl

/-- Statement $(\mathfrak{B}_h)$ in primal affine-minorant form: for every $a' \in
\mathrm{dom}\,h^\ast$, there exists $(u, \bar{\lambda}) \in U \times Y^\ast$ such that
$F_u(x, y) + \langle \bar{\lambda}, y \rangle \ge \langle a', x \rangle - h^\ast(a')$ for all
$(x, y) \in X \times Y$. -/
def StmtRobBhPrimal (F : U → X × Y → EReal) (h : X → EReal) : Prop :=
  ∀ a' ∈ effectiveDomain (primalConjugate h),
    ∃ (u : U) (l : WeakDual ℝ Y),
      ∀ (x : X) (y : Y), (a' x : EReal) - primalConjugate h a' ≤ F u (x, y) + (l y : EReal)

theorem stmtRobBhPrimal_def (F : U → X × Y → EReal) (h : X → EReal) :
    StmtRobBhPrimal F h =
      (∀ a' ∈ effectiveDomain (primalConjugate h),
        ∃ (u : U) (l : WeakDual ℝ Y),
          ∀ (x : X) (y : Y),
            (a' x : EReal) - primalConjugate h a' ≤ F u (x, y) + (l y : EReal)) := (rfl)

theorem stmtRobBhPrimal_iff {F : U → X × Y → EReal} {h : X → EReal} :
    StmtRobBhPrimal F h ↔
      ∀ a' ∈ effectiveDomain (primalConjugate h),
        ∃ (u : U) (l : WeakDual ℝ Y),
          ∀ (x : X) (y : Y),
            (a' x : EReal) - primalConjugate h a' ≤ F u (x, y) + (l y : EReal) := Iff.rfl

/-- Validity of the robust $S_{\{F_u\}_{u \in U}}^h$-procedure with right-hand side $h$:
$(\mathfrak{A}_h) \Longleftrightarrow (\mathfrak{B}_h)$. -/
def IsValidRobustSProcedureRHS (F : U → X × Y → EReal) (h : X → EReal) : Prop :=
  StmtRobAh F h ↔ StmtRobBh F h

theorem isValidRobustSProcedureRHS_def (F : U → X × Y → EReal) (h : X → EReal) :
    IsValidRobustSProcedureRHS F h = (StmtRobAh F h ↔ StmtRobBh F h) := (rfl)

theorem isValidRobustSProcedureRHS_iff {F : U → X × Y → EReal} {h : X → EReal} :
    IsValidRobustSProcedureRHS F h ↔ (StmtRobAh F h ↔ StmtRobBh F h) := Iff.rfl

/-- Deterministic statement $(\mathbb{B}_h)$: for every $a' \in \mathrm{dom}\,h^\ast$, there exists
$\mu \in Y^\ast$ such that $G^\ast(a', \mu) \le h^\ast(a')$. -/
def StmtDetBh (G : X × Y → EReal) (h : X → EReal) : Prop :=
  ∀ a' ∈ effectiveDomain (primalConjugate h),
    ∃ μ : WeakDual ℝ Y, rockafellianConjugate G (a', μ) ≤ primalConjugate h a'

theorem stmtDetBh_def (G : X × Y → EReal) (h : X → EReal) :
    StmtDetBh G h =
      (∀ a' ∈ effectiveDomain (primalConjugate h),
        ∃ μ : WeakDual ℝ Y, rockafellianConjugate G (a', μ) ≤ primalConjugate h a') := (rfl)

theorem stmtDetBh_iff {G : X × Y → EReal} {h : X → EReal} :
    StmtDetBh G h ↔
      ∀ a' ∈ effectiveDomain (primalConjugate h),
        ∃ μ : WeakDual ℝ Y, rockafellianConjugate G (a', μ) ≤ primalConjugate h a' := Iff.rfl

/-- Validity of the deterministic $S_G^h$-procedure with right-hand side $h$:
$(\mathbb{A}_h) \Longleftrightarrow (\mathbb{B}_h)$. -/
def IsValidSProcedureRHS (G : X × Y → EReal) (h : X → EReal) : Prop :=
  StmtDetAh G h ↔ StmtDetBh G h

theorem isValidSProcedureRHS_def (G : X × Y → EReal) (h : X → EReal) :
    IsValidSProcedureRHS G h = (StmtDetAh G h ↔ StmtDetBh G h) := (rfl)

theorem isValidSProcedureRHS_iff {G : X × Y → EReal} {h : X → EReal} :
    IsValidSProcedureRHS G h ↔ (StmtDetAh G h ↔ StmtDetBh G h) := Iff.rfl

end SProcedureRHSDual

end Papers.arxiv_2512_22561

end

end
