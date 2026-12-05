module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Multiple Rota–Baxter Algebras and Multiple Rota–Baxter Modules

This module formalizes the foundational definitions, constructions, and algebraic properties of
multiple Rota–Baxter algebras, left and right multiple Rota–Baxter modules, and multiple
Rota–Baxter bimodules under standard Lean axioms, over a commutative unital base ring $k$ and
arbitrary (not necessarily commutative) unital associative $k$-algebras.

## Main declarations

- `IsPairWeightMultipleRotaBaxter`, `IsMultipleRotaBaxterAlgebra`, `IsMatchingRotaBaxterAlgebra`,
  `IsLeftMRBIdeal`, `restrictIdealOp`: multiple Rota–Baxter operator families of general pair
  weight $(\mu_\Omega, \nu_\Omega)$ and diagonal pair weight $(\lambda_\Omega, \lambda_\Omega)$,
  bridges to single Rota–Baxter operators and matching Rota–Baxter algebras, and operator-invariant
  left ideals.
- `IsLeftMRBModule`, `IsLeftMRBHom`, `LeftMRBHom`, `LeftMRBEquiv`, `IsLeftMRBSubmodule`,
  `restrictSubmoduleOp`, `quotientLeftOp`, `IsLeftMRBModule.quotient`,
  `quotientKerLeftMRBEquivRange`, `quotientKerLeftMRBEquivOfSurjective`: left multiple
  Rota–Baxter modules, $k$-linear hom-module structure on bundled morphisms, bundled
  isomorphisms, invariant submodules, quotient multiple Rota–Baxter modules, universal lifts, and
  first isomorphism equivalences.
- `linearCombWeight`, `linearCombOp`, `IsMultipleRotaBaxterAlgebra.linearComb`,
  `IsLeftMRBModule.linearComb`: preservation of multiple Rota–Baxter algebra and module structures
  under finitely supported $k$-linear combinations of operators with adjusted weights.
- `IsRightMRBModule`, `IsRightMRBHom`, `RightMRBHom`, `RightMRBEquiv`, `IsRightMRBSubmodule`,
  `quotientRightOp`, `IsMRBBimodule`: right multiple Rota–Baxter modules modeled over
  $R^{\mathrm{op}}$ and compatible $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodules.
- `benchmarkOp1`, `isMultipleRotaBaxterAlgebra_benchmarkOp1`, `benchmarkBimodOpL`,
  `benchmarkBimodOpR`, `isMRBBimodule_benchmark`: non-commutative multi-operator benchmark
  realizations over $\mathbb{Z}$ on $M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$ and
  $M_2(\mathbb{Z})[\varepsilon]$.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 2.1):
  - Definition 2.1 & Eq. `\label{a_0}`: `IsPairWeightMultipleRotaBaxter`,
    `IsMultipleRotaBaxterAlgebra`, `IsMultipleRotaBaxterAlgebra.map_mul_map_factored`,
    `IsLeftMRBIdeal`, `restrictIdealOp`.
  - Remark 2.2(a, b): `isPairWeightMultipleRotaBaxter_left_zero_iff`,
    `isPairWeightMultipleRotaBaxter_right_zero_iff`, `IsMatchingRotaBaxterAlgebra`,
    `isMatchingRotaBaxterAlgebra_iff_pairWeight`.
  - Definition 2.3 & Eq. `\label{a}`: `IsLeftMRBModule`, `IsLeftMRBHom`, `LeftMRBHom`,
    `LeftMRBEquiv`, `IsLeftMRBSubmodule`, `restrictSubmoduleOp`,
    `IsLeftMRBModule.restrictSubmodule`.
  - Lemma 2.4 (`\label{A}`): `quotientLeftOp`, `quotientLeftOp_mk`, `IsLeftMRBModule.quotient`,
    `quotientMkLeftMRBHom`, `quotientLiftLeftMRBHom`, `quotientKerLeftMRBEquivRange`,
    `quotientKerLeftMRBEquivOfSurjective`.
  - Example 2.5(a, b): `IsMultipleRotaBaxterAlgebra.isLeftMRBModule_self`,
    `IsMultipleRotaBaxterAlgebra.isLeftMRBModule_ideal`,
    `IsMultipleRotaBaxterAlgebra.isLeftMRBModule_quotientIdeal`.
  - Proposition 2.6(a, b): `linearCombWeight`, `linearCombOp`,
    `IsMultipleRotaBaxterAlgebra.linearComb`, `IsLeftMRBModule.linearComb`.
  - Definition 2.7 & Eq. `\label{b}`: `IsRightMRBModule`, `IsRightMRBHom`, `RightMRBHom`,
    `RightMRBEquiv`, `IsRightMRBSubmodule`, `quotientRightOp`, `IsRightMRBModule.quotient`.
  - Definition 2.8: `IsMRBBimodule`, `isMRBBimodule_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16643

/-! ### Multiple Rota–Baxter algebras and left ideals -/

section MultipleRotaBaxterAlgebras

variable {k Ω R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- An $\Omega$-indexed family $P : \Omega \to (R \to_k R)$ of $k$-linear operators on a unital
associative $k$-algebra $R$ satisfies the multiple Rota–Baxter identity of pair weight $(\mu, \nu)$
if $P_\alpha(r_1) P_\beta(r_2) = P_\alpha(r_1 P_\beta(r_2)) + P_\beta(P_\alpha(r_1) r_2)
+ \mu_\beta P_\alpha(r_1 r_2) + \nu_\alpha P_\beta(r_1 r_2)$ for all $\alpha, \beta \in \Omega$ and
$r_1, r_2 \in R$. -/
def IsPairWeightMultipleRotaBaxter (μ ν : Ω → k) (P : Ω → R →ₗ[k] R) : Prop :=
  ∀ α β : Ω, ∀ r₁ r₂ : R, P α r₁ * P β r₂ =
    P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + μ β • P α (r₁ * r₂) + ν α • P β (r₁ * r₂)

lemma isPairWeightMultipleRotaBaxter_def (μ ν : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsPairWeightMultipleRotaBaxter μ ν P = (∀ α β : Ω, ∀ r₁ r₂ : R, P α r₁ * P β r₂ =
      P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + μ β • P α (r₁ * r₂) + ν α • P β (r₁ * r₂)) := rfl

@[simp, grind =]
lemma isPairWeightMultipleRotaBaxter_iff (μ ν : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsPairWeightMultipleRotaBaxter μ ν P ↔ ∀ α β : Ω, ∀ r₁ r₂ : R, P α r₁ * P β r₂ =
      P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + μ β • P α (r₁ * r₂) + ν α • P β (r₁ * r₂) := Iff.rfl

lemma IsPairWeightMultipleRotaBaxter.map_mul_map {μ ν : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsPairWeightMultipleRotaBaxter μ ν P) (α β : Ω) (r₁ r₂ : R) :
    P α r₁ * P β r₂ =
      P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + μ β • P α (r₁ * r₂) + ν α • P β (r₁ * r₂) :=
  hP α β r₁ r₂

/-- Factored form of the pair-weight multiple Rota–Baxter identity:
$P_\alpha(r_1) P_\beta(r_2) = P_\alpha(r_1 P_\beta(r_2) + \mu_\beta (r_1 r_2))
+ P_\beta(P_\alpha(r_1) r_2 + \nu_\alpha (r_1 r_2))$. -/
theorem IsPairWeightMultipleRotaBaxter.map_mul_map_factored {μ ν : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsPairWeightMultipleRotaBaxter μ ν P) (α β : Ω) (r₁ r₂ : R) :
    P α r₁ * P β r₂ =
      P α (r₁ * P β r₂ + μ β • (r₁ * r₂)) + P β (P α r₁ * r₂ + ν α • (r₁ * r₂)) := by
  rw [hP.map_mul_map α β r₁ r₂, map_add, map_smul, map_add, map_smul]; abel

/-- An $\Omega$-indexed family $P : \Omega \to (R \to_k R)$ of $k$-linear operators makes $(R, P)$
a multiple Rota–Baxter algebra of pair weight $(\mathrm{wt}, \mathrm{wt})$ if
$P_\alpha(r_1) P_\beta(r_2) = P_\alpha(r_1 P_\beta(r_2)) + P_\beta(P_\alpha(r_1) r_2)
+ \mathrm{wt}_\beta P_\alpha(r_1 r_2) + \mathrm{wt}_\alpha P_\beta(r_1 r_2)$
for all $\alpha, \beta \in \Omega$ and $r_1, r_2 \in R$. -/
def IsMultipleRotaBaxterAlgebra (wt : Ω → k) (P : Ω → R →ₗ[k] R) : Prop :=
  ∀ α β : Ω, ∀ r₁ r₂ : R, P α r₁ * P β r₂ =
    P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂) + wt α • P β (r₁ * r₂)

lemma isMultipleRotaBaxterAlgebra_def (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsMultipleRotaBaxterAlgebra wt P = (∀ α β : Ω, ∀ r₁ r₂ : R, P α r₁ * P β r₂ =
      P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂) + wt α • P β (r₁ * r₂)) := rfl

@[simp, grind =]
lemma isMultipleRotaBaxterAlgebra_iff (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsMultipleRotaBaxterAlgebra wt P ↔ ∀ α β : Ω, ∀ r₁ r₂ : R, P α r₁ * P β r₂ =
      P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂) + wt α • P β (r₁ * r₂) := Iff.rfl

/-- `IsMultipleRotaBaxterAlgebra wt P` is equivalent to `IsPairWeightMultipleRotaBaxter wt wt P`. -/
theorem isMultipleRotaBaxterAlgebra_iff_pairWeight (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsMultipleRotaBaxterAlgebra wt P ↔ IsPairWeightMultipleRotaBaxter wt wt P := Iff.rfl

lemma IsMultipleRotaBaxterAlgebra.map_mul_map {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) (α β : Ω) (r₁ r₂ : R) :
    P α r₁ * P β r₂ =
      P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂) + wt α • P β (r₁ * r₂) :=
  hP α β r₁ r₂

/-- Factored form of the multiple Rota–Baxter algebra identity:
$P_\alpha(r_1) P_\beta(r_2) = P_\alpha(r_1 P_\beta(r_2) + \mathrm{wt}_\beta (r_1 r_2))
+ P_\beta(P_\alpha(r_1) r_2 + \mathrm{wt}_\alpha (r_1 r_2))$. -/
theorem IsMultipleRotaBaxterAlgebra.map_mul_map_factored {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) (α β : Ω) (r₁ r₂ : R) :
    P α r₁ * P β r₂ =
      P α (r₁ * P β r₂ + wt β • (r₁ * r₂)) + P β (P α r₁ * r₂ + wt α • (r₁ * r₂)) :=
  IsPairWeightMultipleRotaBaxter.map_mul_map_factored hP α β r₁ r₂

/-- Over a singleton index type $\Omega$, a pair-weight multiple Rota–Baxter operator family of
weight $(w, 0)$ is equivalent to a classical Rota–Baxter operator of weight $w$. -/
theorem isPairWeightMultipleRotaBaxter_left_zero_iff [Unique Ω] (w : k) (P : Ω → R →ₗ[k] R) :
    IsPairWeightMultipleRotaBaxter (fun _ ↦ w) 0 P ↔ IsRotaBaxterOperator w (P default) := by
  constructor
  · intro h x y
    have hxy := h default default x y
    simp only [Pi.zero_apply, zero_smul, add_zero, ← map_smul, ← map_add] at hxy
    rw [hxy, add_comm (x * P default y) (P default x * y)]
  · intro h α β x y
    rw [Unique.eq_default α, Unique.eq_default β, h x y]
    simp only [Pi.zero_apply, zero_smul, add_zero, map_add, map_smul]; abel

/-- Over a singleton index type $\Omega$, a pair-weight multiple Rota–Baxter operator family of
weight $(0, w)$ is equivalent to a classical Rota–Baxter operator of weight $w$. -/
theorem isPairWeightMultipleRotaBaxter_right_zero_iff [Unique Ω] (w : k) (P : Ω → R →ₗ[k] R) :
    IsPairWeightMultipleRotaBaxter 0 (fun _ ↦ w) P ↔ IsRotaBaxterOperator w (P default) := by
  constructor
  · intro h x y
    have hxy := h default default x y
    simp only [Pi.zero_apply, zero_smul, add_zero, ← map_smul, ← map_add] at hxy
    rw [hxy, add_comm (x * P default y) (P default x * y)]
  · intro h α β x y
    rw [Unique.eq_default α, Unique.eq_default β, h x y]
    simp only [Pi.zero_apply, zero_smul, add_zero, map_add, map_smul]; abel

/-- An $\Omega$-indexed family $P : \Omega \to (R \to_k R)$ of $k$-linear operators makes $(R, P)$
a matching Rota–Baxter algebra of weight $\mathrm{wt}$ if
$P_\alpha(r_1) P_\beta(r_2) = P_\alpha(r_1 P_\beta(r_2)) + P_\beta(P_\alpha(r_1) r_2)
+ \mathrm{wt}_\beta P_\alpha(r_1 r_2)$ for all $\alpha, \beta \in \Omega$ and $r_1, r_2 \in R$. -/
def IsMatchingRotaBaxterAlgebra (wt : Ω → k) (P : Ω → R →ₗ[k] R) : Prop :=
  ∀ α β : Ω, ∀ r₁ r₂ : R,
    P α r₁ * P β r₂ = P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂)

lemma isMatchingRotaBaxterAlgebra_def (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsMatchingRotaBaxterAlgebra wt P = (∀ α β : Ω, ∀ r₁ r₂ : R,
      P α r₁ * P β r₂ = P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂)) := rfl

@[simp, grind =]
lemma isMatchingRotaBaxterAlgebra_iff (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsMatchingRotaBaxterAlgebra wt P ↔ ∀ α β : Ω, ∀ r₁ r₂ : R,
      P α r₁ * P β r₂ = P α (r₁ * P β r₂) + P β (P α r₁ * r₂) + wt β • P α (r₁ * r₂) := Iff.rfl

/-- Every matching Rota–Baxter algebra of weight $\mathrm{wt}$ is equivalently a multiple
Rota–Baxter algebra of pair weight $(\mathrm{wt}, 0)$. -/
theorem isMatchingRotaBaxterAlgebra_iff_pairWeight (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsMatchingRotaBaxterAlgebra wt P ↔ IsPairWeightMultipleRotaBaxter wt 0 P := by
  simp only [isMatchingRotaBaxterAlgebra_iff, isPairWeightMultipleRotaBaxter_iff, Pi.zero_apply,
    zero_smul, add_zero]

/-- A left ideal $I$ of $R$ is a left $(R, P_\Omega)$-ideal if $P_\omega(I) \subseteq I$ for every
$\omega \in \Omega$. -/
def IsLeftMRBIdeal (P : Ω → R →ₗ[k] R) (I : Ideal R) : Prop := ∀ ω : Ω, ∀ x ∈ I, P ω x ∈ I

lemma isLeftMRBIdeal_def (P : Ω → R →ₗ[k] R) (I : Ideal R) :
    IsLeftMRBIdeal P I = (∀ ω : Ω, ∀ x ∈ I, P ω x ∈ I) := rfl

@[simp, grind =]
lemma isLeftMRBIdeal_iff (P : Ω → R →ₗ[k] R) (I : Ideal R) :
    IsLeftMRBIdeal P I ↔ ∀ ω : Ω, ∀ x ∈ I, P ω x ∈ I := Iff.rfl

/-- Restriction of the operator family $P$ to an invariant left ideal $I$ of $R$. -/
def restrictIdealOp (P : Ω → R →ₗ[k] R) (I : Ideal R) (hI : IsLeftMRBIdeal P I)
    (ω : Ω) : I →ₗ[k] I where
  toFun x := ⟨P ω x.1, by exact hI ω x.1 x.2⟩
  map_add' x y := by exact Subtype.ext (map_add (P ω) x.1 y.1)
  map_smul' c x := by exact Subtype.ext (map_smul (P ω) c x.1)

@[simp, grind =]
lemma coe_restrictIdealOp_apply (P : Ω → R →ₗ[k] R) (I : Ideal R) (hI : IsLeftMRBIdeal P I)
    (ω : Ω) (x : I) : (restrictIdealOp P I hI ω x : R) = P ω x := rfl

end MultipleRotaBaxterAlgebras

/-! ### Left multiple Rota–Baxter modules, morphisms, submodules, and quotients -/

section LeftMRBModuleDefs

variable {k Ω R M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M]

/-- A left $R$-module $M$ equipped with $k$-linear operators
$m_{\mathrm{op}} : \Omega \to (M \to_k M)$ is a left $(R, P_\Omega)$-module of pair weight
$(\mathrm{wt}, \mathrm{wt})$ if
$P_\alpha(x) \cdot m_{\mathrm{op},\beta}(m) =
  m_{\mathrm{op},\alpha}(x \cdot m_{\mathrm{op},\beta}(m))
  + m_{\mathrm{op},\beta}(P_\alpha(x) \cdot m)
  + \mathrm{wt}_\beta m_{\mathrm{op},\alpha}(x \cdot m)
  + \mathrm{wt}_\alpha m_{\mathrm{op},\beta}(x \cdot m)$
for all $\alpha, \beta \in \Omega$, $x \in R$, and $m \in M$. -/
def IsLeftMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Prop :=
  ∀ α β : Ω, ∀ (x : R) (m : M), P α x • mOp β m =
    mOp α (x • mOp β m) + mOp β (P α x • m) + wt β • mOp α (x • m) + wt α • mOp β (x • m)

lemma isLeftMRBModule_def (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsLeftMRBModule wt P mOp = (∀ α β : Ω, ∀ (x : R) (m : M), P α x • mOp β m =
      mOp α (x • mOp β m) + mOp β (P α x • m) + wt β • mOp α (x • m) + wt α • mOp β (x • m)) :=
  rfl

@[simp, grind =]
lemma isLeftMRBModule_iff (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsLeftMRBModule wt P mOp ↔ ∀ α β : Ω, ∀ (x : R) (m : M), P α x • mOp β m =
      mOp α (x • mOp β m) + mOp β (P α x • m) + wt β • mOp α (x • m) + wt α • mOp β (x • m) :=
  Iff.rfl

lemma IsLeftMRBModule.smul_op {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (α β : Ω) (x : R) (m : M) :
    P α x • mOp β m =
      mOp α (x • mOp β m) + mOp β (P α x • m) + wt β • mOp α (x • m) + wt α • mOp β (x • m) :=
  hM α β x m

end LeftMRBModuleDefs

section LeftOperatedPredicates

variable {k Ω R M N : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module R M] [AddCommGroup N] [Module k N] [Module R N]

/-- A left $R$-linear map $f : M \to_R N$ is a left $(R, P_\Omega)$-module homomorphism if it
intertwines $m_{\mathrm{op},\omega}$ and $n_{\mathrm{op},\omega}$ for every $\omega \in \Omega$. -/
def IsLeftMRBHom (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[R] N) : Prop :=
  ∀ ω : Ω, ∀ m : M, f (mOp ω m) = nOp ω (f m)

lemma isLeftMRBHom_def (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[R] N) :
    IsLeftMRBHom mOp nOp f = (∀ ω : Ω, ∀ m : M, f (mOp ω m) = nOp ω (f m)) := rfl

@[simp, grind =]
lemma isLeftMRBHom_iff (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[R] N) :
    IsLeftMRBHom mOp nOp f ↔ ∀ ω : Ω, ∀ m : M, f (mOp ω m) = nOp ω (f m) := Iff.rfl

/-- An $R$-submodule $S \subseteq M$ is a left $(R, P_\Omega)$-submodule if
$m_{\mathrm{op},\omega}(S) \subseteq S$ for every $\omega \in \Omega$. -/
def IsLeftMRBSubmodule (mOp : Ω → M →ₗ[k] M) (S : Submodule R M) : Prop :=
  ∀ ω : Ω, ∀ x ∈ S, mOp ω x ∈ S

lemma isLeftMRBSubmodule_def (mOp : Ω → M →ₗ[k] M) (S : Submodule R M) :
    IsLeftMRBSubmodule mOp S = (∀ ω : Ω, ∀ x ∈ S, mOp ω x ∈ S) := rfl

@[simp, grind =]
lemma isLeftMRBSubmodule_iff (mOp : Ω → M →ₗ[k] M) (S : Submodule R M) :
    IsLeftMRBSubmodule mOp S ↔ ∀ ω : Ω, ∀ x ∈ S, mOp ω x ∈ S := Iff.rfl

end LeftOperatedPredicates

section LeftMRBMorphisms

/-- Bundled homomorphism of left $\Omega$-operated $R$-modules (and in particular of left
$(R, P_\Omega)$-modules): an $R$-linear map $f : M \to_R N$ commuting with $m_{\mathrm{op}}$ and
$n_{\mathrm{op}}$. -/
structure LeftMRBHom {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module R M] [AddCommGroup N] [Module k N] [Module R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) extends M →ₗ[R] N where
  /-- Intertwining property $f(m_{\mathrm{op},\omega}(m)) = n_{\mathrm{op},\omega}(f(m))$. -/
  map_op' : ∀ ω : Ω, ∀ m : M, toFun (mOp ω m) = nOp ω (toFun m)

namespace LeftMRBHom

variable {k Ω R M N L D : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module R M] [AddCommGroup N] [Module k N] [Module R N]
  [AddCommGroup L] [Module k L] [Module R L] [AddCommGroup D] [Module k D] [Module R D]
  {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} {lOp : Ω → L →ₗ[k] L} {dOp : Ω → D →ₗ[k] D}

lemma toLinearMap_injective : Function.Injective (toLinearMap : LeftMRBHom R mOp nOp → M →ₗ[R] N)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled left multiple Rota–Baxter module homomorphisms. -/
instance instFunLike : FunLike (LeftMRBHom R mOp nOp) M N where
  coe f := f.toFun
  coe_injective _ _ h := by exact toLinearMap_injective (LinearMap.ext (congr_fun h))

/-- `LinearMapClass` instance over $R$ for `LeftMRBHom`. -/
instance instLinearMapClass : LinearMapClass (LeftMRBHom R mOp nOp) R M N where
  map_add f := by exact f.map_add'
  map_smulₛₗ f := by exact f.map_smul'

/-- Coercion of a `LeftMRBHom` to its underlying $R$-linear map. -/
instance instCoeOutLinearMap : CoeOut (LeftMRBHom R mOp nOp) (M →ₗ[R] N) where coe := toLinearMap

/-- Two bundled left multiple Rota–Baxter module homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : LeftMRBHom R mOp nOp} (h : ∀ m : M, f m = g m) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_toLinearMap (f : LeftMRBHom R mOp nOp) : ⇑f.toLinearMap = ⇑f := rfl
@[simp, grind =]
lemma toLinearMap_apply (f : LeftMRBHom R mOp nOp) (m : M) : f.toLinearMap m = f m := rfl
@[simp, grind =]
lemma mk_apply (f : M →ₗ[R] N) (hop : ∀ ω m, f (mOp ω m) = nOp ω (f m)) (m : M) :
    (⟨f, hop⟩ : LeftMRBHom R mOp nOp) m = f m := rfl
@[simp]
lemma map_op (f : LeftMRBHom R mOp nOp) (ω : Ω) (m : M) : f (mOp ω m) = nOp ω (f m) := f.map_op' ω m

/-- Every `LeftMRBHom` preserves $k$-scalar multiplication when $M$ and $N$ form scalar towers. -/
@[simp, grind =]
theorem map_smul_of_tower [SMul k R] [IsScalarTower k R M] [IsScalarTower k R N]
    (f : LeftMRBHom R mOp nOp) (c : k) (m : M) : f (c • m) = c • f m :=
  f.toLinearMap.map_smul_of_tower c m

/-- Every bundled `LeftMRBHom` satisfies `IsLeftMRBHom`. -/
theorem isLeftMRBHom (f : LeftMRBHom R mOp nOp) : IsLeftMRBHom mOp nOp f.toLinearMap := f.map_op'

/-- Construct a `LeftMRBHom` from an $R$-linear map satisfying `IsLeftMRBHom`. -/
def ofIsLeftMRBHom (f : M →ₗ[R] N) (hf : IsLeftMRBHom mOp nOp f) : LeftMRBHom R mOp nOp :=
  ⟨f, by exact hf⟩

@[simp, grind =]
lemma ofIsLeftMRBHom_apply (f : M →ₗ[R] N) (hf : IsLeftMRBHom mOp nOp f) (m : M) :
    ofIsLeftMRBHom f hf m = f m := rfl

/-- Zero homomorphism of left multiple Rota–Baxter modules. -/
instance instZero : Zero (LeftMRBHom R mOp nOp) :=
  ⟨⟨0, by intro ω _; exact (map_zero (nOp ω)).symm⟩⟩
/-- Pointwise addition of left multiple Rota–Baxter module homomorphisms. -/
instance instAdd : Add (LeftMRBHom R mOp nOp) := ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap, by
  intro ω m; change f (mOp ω m) + g (mOp ω m) = nOp ω (f m + g m)
  rw [f.map_op, g.map_op, map_add]⟩⟩
/-- Pointwise negation of a left multiple Rota–Baxter module homomorphism. -/
instance instNeg : Neg (LeftMRBHom R mOp nOp) := ⟨fun f ↦ ⟨-f.toLinearMap, by
  intro ω m; change -f (mOp ω m) = nOp ω (-f m); rw [f.map_op, map_neg]⟩⟩
/-- Pointwise subtraction of left multiple Rota–Baxter module homomorphisms. -/
instance instSub : Sub (LeftMRBHom R mOp nOp) := ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap, by
  intro ω m; change f (mOp ω m) - g (mOp ω m) = nOp ω (f m - g m)
  rw [f.map_op, g.map_op, map_sub]⟩⟩
/-- Natural-number scalar multiplication on `LeftMRBHom`. -/
instance instSMulNat : SMul ℕ (LeftMRBHom R mOp nOp) := ⟨fun n f ↦ ⟨n • f.toLinearMap, by
  intro ω m; change n • f (mOp ω m) = nOp ω (n • f m); rw [f.map_op, map_nsmul]⟩⟩
/-- Integer scalar multiplication on `LeftMRBHom`. -/
instance instSMulInt : SMul ℤ (LeftMRBHom R mOp nOp) := ⟨fun z f ↦ ⟨z • f.toLinearMap, by
  intro ω m; change z • f (mOp ω m) = nOp ω (z • f m); rw [f.map_op, map_zsmul]⟩⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : LeftMRBHom R mOp nOp) m = 0 := rfl
@[simp, grind =] lemma add_apply (f g : LeftMRBHom R mOp nOp) (m : M) : (f + g) m = f m + g m := rfl
@[simp, grind =] lemma neg_apply (f : LeftMRBHom R mOp nOp) (m : M) : (-f) m = -f m := rfl
@[simp, grind =] lemma sub_apply (f g : LeftMRBHom R mOp nOp) (m : M) : (f - g) m = f m - g m := rfl
@[simp, grind =]
lemma nsmul_apply (n : ℕ) (f : LeftMRBHom R mOp nOp) (m : M) : (n • f) m = n • f m := rfl
@[simp, grind =]
lemma zsmul_apply (z : ℤ) (f : LeftMRBHom R mOp nOp) (m : M) : (z • f) m = z • f m := rfl

/-- Additive abelian group structure on `LeftMRBHom R mOp nOp`. -/
instance instAddCommGroup : AddCommGroup (LeftMRBHom R mOp nOp) :=
  toLinearMap_injective.addCommGroup toLinearMap (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)

/-- Pointwise $k$-scalar multiplication on `LeftMRBHom R mOp nOp` over a $k$-algebra $R$. -/
instance instModule [Algebra k R] [IsScalarTower k R N] : Module k (LeftMRBHom R mOp nOp) where
  smul c f :=
    { toFun := fun m ↦ c • f m
      map_add' := by intro x y; rw [map_add, smul_add]
      map_smul' := by
        intro r m; simp only [RingHom.id_apply, map_smul]
        rw [← IsScalarTower.algebraMap_smul R c, ← mul_smul, Algebra.commutes, mul_smul,
          IsScalarTower.algebraMap_smul]
      map_op' := by intro ω m; rw [f.map_op, map_smul] }
  one_smul f := by exact ext fun m ↦ one_smul k (f m)
  mul_smul c₁ c₂ f := by exact ext fun m ↦ mul_smul c₁ c₂ (f m)
  smul_zero c := by exact ext fun _ ↦ smul_zero c
  smul_add c f g := by exact ext fun m ↦ smul_add c (f m) (g m)
  add_smul c₁ c₂ f := by exact ext fun m ↦ add_smul c₁ c₂ (f m)
  zero_smul f := by exact ext fun m ↦ zero_smul k (f m)

@[simp, grind =]
lemma smul_apply [Algebra k R] [IsScalarTower k R N] (c : k) (f : LeftMRBHom R mOp nOp) (m : M) :
    (c • f) m = c • f m := rfl

variable (R mOp) in
/-- Identity homomorphism of a left multiple Rota–Baxter module. -/
def id : LeftMRBHom R mOp mOp := ⟨LinearMap.id, by intro _ _; rfl⟩

@[simp, grind =] lemma id_apply (m : M) : id R mOp m = m := rfl
@[simp, grind =] lemma toLinearMap_id : (id R mOp).toLinearMap = LinearMap.id := rfl

/-- Composition of bundled left multiple Rota–Baxter module homomorphisms. -/
def comp (g : LeftMRBHom R nOp lOp) (f : LeftMRBHom R mOp nOp) : LeftMRBHom R mOp lOp :=
  ⟨g.toLinearMap.comp f.toLinearMap, by
    intro ω m; change g (f (mOp ω m)) = lOp ω (g (f m)); rw [f.map_op, g.map_op]⟩

@[simp, grind =]
lemma comp_apply (g : LeftMRBHom R nOp lOp) (f : LeftMRBHom R mOp nOp) (m : M) :
    (g.comp f) m = g (f m) := rfl
@[simp, grind =]
lemma toLinearMap_comp (g : LeftMRBHom R nOp lOp) (f : LeftMRBHom R mOp nOp) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Associativity of composition for `LeftMRBHom`. -/
theorem comp_assoc (h : LeftMRBHom R lOp dOp) (g : LeftMRBHom R nOp lOp)
    (f : LeftMRBHom R mOp nOp) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp, grind =]
theorem id_comp (f : LeftMRBHom R mOp nOp) : (id R nOp).comp f = f := ext fun _ ↦ rfl
@[simp, grind =]
theorem comp_id (f : LeftMRBHom R mOp nOp) : f.comp (id R mOp) = f := ext fun _ ↦ rfl

/-- Kernel of a `LeftMRBHom` as an $R$-submodule of the domain. -/
def ker (f : LeftMRBHom R mOp nOp) : Submodule R M := LinearMap.ker f.toLinearMap
lemma ker_def (f : LeftMRBHom R mOp nOp) : f.ker = LinearMap.ker f.toLinearMap := rfl
@[simp, grind =] lemma mem_ker (f : LeftMRBHom R mOp nOp) (m : M) : m ∈ f.ker ↔ f m = 0 := Iff.rfl

/-- The kernel of a `LeftMRBHom` is an operator-invariant submodule. -/
theorem isLeftMRBSubmodule_ker (f : LeftMRBHom R mOp nOp) : IsLeftMRBSubmodule mOp f.ker := by
  intro ω x hx; rw [mem_ker] at hx ⊢; rw [f.map_op, hx, map_zero]

/-- Range of a `LeftMRBHom` as an $R$-submodule of the codomain. -/
def range (f : LeftMRBHom R mOp nOp) : Submodule R N := LinearMap.range f.toLinearMap
lemma range_def (f : LeftMRBHom R mOp nOp) : f.range = LinearMap.range f.toLinearMap := rfl
@[simp, grind =]
lemma mem_range (f : LeftMRBHom R mOp nOp) (n : N) : n ∈ f.range ↔ ∃ m : M, f m = n := Iff.rfl

/-- The range of a `LeftMRBHom` is an operator-invariant submodule. -/
theorem isLeftMRBSubmodule_range (f : LeftMRBHom R mOp nOp) : IsLeftMRBSubmodule nOp f.range := by
  rintro ω _ ⟨m, rfl⟩; exact ⟨mOp ω m, f.map_op ω m⟩

end LeftMRBHom

/-- Bundled isomorphism of left $\Omega$-operated $R$-modules (and in particular of left
$(R, P_\Omega)$-modules): an $R$-linear equivalence $e : M \simeq_R N$ commuting with
$m_{\mathrm{op}}$ and $n_{\mathrm{op}}$. -/
structure LeftMRBEquiv {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module R M] [AddCommGroup N] [Module k N] [Module R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) extends M ≃ₗ[R] N where
  /-- Intertwining property $e(m_{\mathrm{op},\omega}(m)) = n_{\mathrm{op},\omega}(e(m))$. -/
  map_op' : ∀ ω : Ω, ∀ m : M, toFun (mOp ω m) = nOp ω (toFun m)

namespace LeftMRBEquiv

variable {k Ω R M N L : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module R M] [AddCommGroup N] [Module k N] [Module R N]
  [AddCommGroup L] [Module k L] [Module R L]
  {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} {lOp : Ω → L →ₗ[k] L}

lemma toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : LeftMRBEquiv R mOp nOp → M ≃ₗ[R] N)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance for `LeftMRBEquiv`. -/
instance instEquivLike : EquivLike (LeftMRBEquiv R mOp nOp) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := by exact e.left_inv
  right_inv e := by exact e.right_inv
  coe_injective' _ _ h _ := by exact toLinearEquiv_injective (LinearEquiv.ext (congr_fun h))

/-- `LinearEquivClass` instance over $R$ for `LeftMRBEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (LeftMRBEquiv R mOp nOp) R M N where
  map_add e := by exact e.map_add'
  map_smulₛₗ e := by exact e.map_smul'

/-- Two bundled left multiple Rota–Baxter module equivalences are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : LeftMRBEquiv R mOp nOp} (h : ∀ m : M, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toLinearEquiv (e : LeftMRBEquiv R mOp nOp) : ⇑e.toLinearEquiv = ⇑e := rfl
@[simp, grind =]
lemma toLinearEquiv_apply (e : LeftMRBEquiv R mOp nOp) (m : M) : e.toLinearEquiv m = e m := rfl
@[simp, grind =]
lemma mk_apply (e : M ≃ₗ[R] N) (hop : ∀ ω m, e (mOp ω m) = nOp ω (e m)) (m : M) :
    (⟨e, hop⟩ : LeftMRBEquiv R mOp nOp) m = e m := rfl
@[simp]
lemma map_op (e : LeftMRBEquiv R mOp nOp) (ω : Ω) (m : M) : e (mOp ω m) = nOp ω (e m) :=
  e.map_op' ω m

/-- Underlying `LeftMRBHom` of a `LeftMRBEquiv`. -/
def toLeftMRBHom (e : LeftMRBEquiv R mOp nOp) : LeftMRBHom R mOp nOp :=
  ⟨e.toLinearEquiv.toLinearMap, by exact e.map_op'⟩
@[simp, grind =]
lemma toLeftMRBHom_apply (e : LeftMRBEquiv R mOp nOp) (m : M) : e.toLeftMRBHom m = e m := rfl

variable (R mOp) in
/-- Reflexive identity equivalence of a left multiple Rota–Baxter module. -/
def refl : LeftMRBEquiv R mOp mOp := ⟨LinearEquiv.refl R M, by intro _ _; rfl⟩
@[simp, grind =] lemma refl_apply (m : M) : refl R mOp m = m := rfl

/-- Inverse equivalence of a `LeftMRBEquiv`. -/
def symm (e : LeftMRBEquiv R mOp nOp) : LeftMRBEquiv R nOp mOp :=
  ⟨e.toLinearEquiv.symm, by
    intro ω n; change e.toLinearEquiv.symm (nOp ω n) = mOp ω (e.toLinearEquiv.symm n)
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, toLinearEquiv_apply, e.map_op, ← toLinearEquiv_apply e,
      e.toLinearEquiv.apply_symm_apply]⟩

@[simp, grind =] lemma symm_apply_apply (e : LeftMRBEquiv R mOp nOp) (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m
@[simp, grind =] lemma apply_symm_apply (e : LeftMRBEquiv R mOp nOp) (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n
/-- The inverse of a `LeftMRBEquiv` commutes with the operator families. -/
lemma symm_map_op (e : LeftMRBEquiv R mOp nOp) (ω : Ω) (n : N) :
    e.symm (nOp ω n) = mOp ω (e.symm n) := e.symm.map_op ω n

/-- Transitive composition of `LeftMRBEquiv` equivalences. -/
def trans (e₁ : LeftMRBEquiv R mOp nOp) (e₂ : LeftMRBEquiv R nOp lOp) : LeftMRBEquiv R mOp lOp :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, by
    intro ω m; change e₂ (e₁ (mOp ω m)) = lOp ω (e₂ (e₁ m)); rw [e₁.map_op, e₂.map_op]⟩
@[simp, grind =]
lemma trans_apply (e₁ : LeftMRBEquiv R mOp nOp) (e₂ : LeftMRBEquiv R nOp lOp) (m : M) :
    e₁.trans e₂ m = e₂ (e₁ m) := rfl

/-- Construct a `LeftMRBEquiv` from a bijective `LeftMRBHom`. -/
noncomputable def ofBijective (f : LeftMRBHom R mOp nOp) (hf : Function.Bijective f) :
    LeftMRBEquiv R mOp nOp := ⟨LinearEquiv.ofBijective f.toLinearMap hf, by exact f.map_op'⟩
@[simp, grind =]
lemma ofBijective_apply (f : LeftMRBHom R mOp nOp) (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := rfl

/-- Transport of `IsLeftMRBModule` forward along a `LeftMRBEquiv`. -/
theorem isLeftMRBModule [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (e : LeftMRBEquiv R mOp nOp) (hM : IsLeftMRBModule wt P mOp) : IsLeftMRBModule wt P nOp := by
  intro α β x n
  obtain ⟨m, rfl⟩ := e.toLinearEquiv.surjective n
  have htower : ∀ (c : k) (u : M), c • e u = e (c • u) :=
    fun c u ↦ (e.toLeftMRBHom.map_smul_of_tower c u).symm
  rw [toLinearEquiv_apply, ← e.map_op β m, ← map_smul e (P α x) (mOp β m),
    ← map_smul e x (mOp β m), ← map_smul e (P α x) m, ← map_smul e x m, ← e.map_op α,
    ← e.map_op β, ← e.map_op α, ← e.map_op β, htower, htower, ← map_add, ← map_add, ← map_add]
  exact congr_arg e (hM α β x m)

/-- `IsLeftMRBModule` is invariant under `LeftMRBEquiv`. -/
theorem isLeftMRBModule_iff [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} (e : LeftMRBEquiv R mOp nOp) :
    IsLeftMRBModule wt P mOp ↔ IsLeftMRBModule wt P nOp :=
  ⟨e.isLeftMRBModule, e.symm.isLeftMRBModule⟩

end LeftMRBEquiv

end LeftMRBMorphisms

section LeftSubmodulesAndQuotients

variable {k Ω R M N : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup N] [Module k N] [Module R N]

/-- Restriction of the operator family $m_{\mathrm{op}}$ to an invariant $R$-submodule
$S \subseteq M$. -/
def restrictSubmoduleOp (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) (ω : Ω) : S →ₗ[k] S where
  toFun x := ⟨mOp ω x.1, by exact hS ω x.1 x.2⟩
  map_add' x y := by exact Subtype.ext (map_add (mOp ω) x.1 y.1)
  map_smul' c x := by exact Subtype.ext (map_smul (mOp ω) c x.1)

@[simp, grind =]
lemma coe_restrictSubmoduleOp_apply (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) (ω : Ω) (x : S) :
    (restrictSubmoduleOp mOp S hS ω x : M) = mOp ω x := rfl

/-- Any operator-invariant $R$-submodule of a left $(R, P_\Omega)$-module inherits a left
$(R, P_\Omega)$-module structure via `restrictSubmoduleOp`. -/
theorem IsLeftMRBModule.restrictSubmodule {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp)
    {S : Submodule R M} (hS : IsLeftMRBSubmodule mOp S) :
    IsLeftMRBModule wt P (restrictSubmoduleOp mOp S hS) :=
  fun α β x m ↦ Subtype.ext (hM α β x m.1)

/-- Canonical inclusion of an invariant submodule as a bundled `LeftMRBHom`. -/
def subtypeLeftMRBHom (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) : LeftMRBHom R (restrictSubmoduleOp mOp S hS) mOp :=
  ⟨S.subtype, by intro _ _; rfl⟩

@[simp, grind =]
lemma subtypeLeftMRBHom_apply (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) (x : S) : subtypeLeftMRBHom mOp S hS x = (x : M) := rfl

/-- Induced $k$-linear operator family $\overline{m}_{\mathrm{op},\omega}(m + S) =
m_{\mathrm{op},\omega}(m) + S$ on the quotient module $M / S$ by an invariant submodule $S$. -/
def quotientLeftOp (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) (ω : Ω) : (M ⧸ S) →ₗ[k] (M ⧸ S) :=
  Submodule.mapQ (S.restrictScalars k) (S.restrictScalars k) (mOp ω) (by exact fun x hx ↦ hS ω x hx)

@[simp, grind =]
lemma quotientLeftOp_mk (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) (ω : Ω) (m : M) :
    quotientLeftOp mOp S hS ω (Submodule.Quotient.mk m) = Submodule.Quotient.mk (mOp ω m) := rfl

/-- The quotient $M / S$ of a left $(R, P_\Omega)$-module $M$ by an invariant submodule $S$ is a
left $(R, P_\Omega)$-module under `quotientLeftOp`. -/
theorem IsLeftMRBModule.quotient {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) {S : Submodule R M} (hS : IsLeftMRBSubmodule mOp S) :
    IsLeftMRBModule wt P (quotientLeftOp mOp S hS) := by
  intro α β x q
  induction q using Submodule.Quotient.induction_on with
  | _ m =>
    simp only [quotientLeftOp_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    exact congr_arg Submodule.Quotient.mk (hM α β x m)

/-- Canonical quotient projection $M \to M / S$ as a bundled `LeftMRBHom`. -/
def quotientMkLeftMRBHom (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) : LeftMRBHom R mOp (quotientLeftOp mOp S hS) :=
  ⟨S.mkQ, by intro _ _; rfl⟩

@[simp, grind =]
lemma quotientMkLeftMRBHom_apply (mOp : Ω → M →ₗ[k] M) (S : Submodule R M)
    (hS : IsLeftMRBSubmodule mOp S) (m : M) :
    quotientMkLeftMRBHom mOp S hS m = Submodule.Quotient.mk m := rfl

/-- Universal lift of a `LeftMRBHom` vanishing on an invariant submodule $S$ to $M / S$. -/
def quotientLiftLeftMRBHom {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (S : Submodule R M) (hS : IsLeftMRBSubmodule mOp S)
    (f : LeftMRBHom R mOp nOp) (hf : S ≤ f.ker) :
    LeftMRBHom R (quotientLeftOp mOp S hS) nOp where
  toLinearMap := S.liftQ f.toLinearMap (by exact hf)
  map_op' := by
    intro ω q; induction q using Submodule.Quotient.induction_on with | _ m => exact f.map_op ω m

@[simp, grind =]
lemma quotientLiftLeftMRBHom_mk {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (S : Submodule R M) (hS : IsLeftMRBSubmodule mOp S)
    (f : LeftMRBHom R mOp nOp) (hf : S ≤ f.ker) (m : M) :
    quotientLiftLeftMRBHom S hS f hf (Submodule.Quotient.mk m) = f m := rfl

@[simp, grind =]
theorem quotientLiftLeftMRBHom_comp_mk {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (S : Submodule R M) (hS : IsLeftMRBSubmodule mOp S)
    (f : LeftMRBHom R mOp nOp) (hf : S ≤ f.ker) :
    (quotientLiftLeftMRBHom S hS f hf).comp (quotientMkLeftMRBHom mOp S hS) = f :=
  LeftMRBHom.ext fun _ ↦ rfl

/-- First isomorphism equivalence $(M / \ker f) \simeq \mathrm{range}(f)$ for bundled left multiple
Rota–Baxter module homomorphisms. -/
noncomputable def quotientKerLeftMRBEquivRange [IsScalarTower k R N]
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} (f : LeftMRBHom R mOp nOp) :
    LeftMRBEquiv R (quotientLeftOp mOp f.ker f.isLeftMRBSubmodule_ker)
      (restrictSubmoduleOp nOp f.range f.isLeftMRBSubmodule_range) where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange
  map_op' := by
    intro ω q
    induction q using Submodule.Quotient.induction_on with
    | _ m => exact Subtype.ext (f.map_op ω m)

@[simp, grind =]
lemma coe_quotientKerLeftMRBEquivRange_mk [IsScalarTower k R N]
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} (f : LeftMRBHom R mOp nOp) (m : M) :
    (quotientKerLeftMRBEquivRange f (Submodule.Quotient.mk m) : N) = f m := rfl

/-- First isomorphism equivalence $(M / \ker f) \simeq N$ for a surjective `LeftMRBHom`. -/
noncomputable def quotientKerLeftMRBEquivOfSurjective {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (f : LeftMRBHom R mOp nOp) (hf : Function.Surjective f) :
    LeftMRBEquiv R (quotientLeftOp mOp f.ker f.isLeftMRBSubmodule_ker) nOp where
  toLinearEquiv := f.toLinearMap.quotKerEquivOfSurjective (by exact hf)
  map_op' := by
    intro ω q; induction q using Submodule.Quotient.induction_on with | _ m => exact f.map_op ω m

@[simp, grind =]
lemma quotientKerLeftMRBEquivOfSurjective_mk {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (f : LeftMRBHom R mOp nOp) (hf : Function.Surjective f) (m : M) :
    quotientKerLeftMRBEquivOfSurjective f hf (Submodule.Quotient.mk m) = f m := rfl

/-- Every multiple Rota–Baxter algebra $(R, P_\Omega)$ is a left $(R, P_\Omega)$-module over itself
via left multiplication. -/
theorem IsMultipleRotaBaxterAlgebra.isLeftMRBModule_self {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) : IsLeftMRBModule wt P P := hP

/-- A left ideal of $R$ is a left $(R, P_\Omega)$-submodule of $R$ if and only if it is a left
$(R, P_\Omega)$-ideal. -/
@[grind =]
lemma isLeftMRBSubmodule_ideal_iff (P : Ω → R →ₗ[k] R) (I : Ideal R) :
    IsLeftMRBSubmodule P I ↔ IsLeftMRBIdeal P I := Iff.rfl

/-- Every left $(R, P_\Omega)$-ideal $I$ of a multiple Rota–Baxter algebra $(R, P_\Omega)$ is a
left $(R, P_\Omega)$-module under `restrictIdealOp`. -/
theorem IsMultipleRotaBaxterAlgebra.isLeftMRBModule_ideal {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) {I : Ideal R} (hI : IsLeftMRBIdeal P I) :
    IsLeftMRBModule wt P (restrictIdealOp P I hI) :=
  hP.isLeftMRBModule_self.restrictSubmodule hI

/-- For any left $(R, P_\Omega)$-ideal $I$ of a multiple Rota–Baxter algebra $(R, P_\Omega)$, the
quotient $R / I$ is a left $(R, P_\Omega)$-module under `quotientLeftOp`. -/
theorem IsMultipleRotaBaxterAlgebra.isLeftMRBModule_quotientIdeal {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) {I : Ideal R} (hI : IsLeftMRBIdeal P I) :
    IsLeftMRBModule wt P (quotientLeftOp P I hI) :=
  hP.isLeftMRBModule_self.quotient hI

end LeftSubmodulesAndQuotients

/-! ### Linear combinations of multiple Rota–Baxter operators -/

section LinearCombinations

variable {k Ω I : Type*} [CommRing k]

/-- Adjusted weight family $\lambda_i = \sum_{\omega \in \Omega} a_{i,\omega} \lambda_\omega$
associated to finitely supported coefficient families $A : I \to (\Omega \to_0 k)$. -/
def linearCombWeight (wt : Ω → k) (A : I → (Ω →₀ k)) (i : I) : k :=
  (A i).sum fun ω a ↦ a * wt ω

lemma linearCombWeight_def (wt : Ω → k) (A : I → (Ω →₀ k)) (i : I) :
    linearCombWeight wt A i = ((A i).sum fun ω a ↦ a * wt ω) := rfl

@[simp, grind =]
lemma linearCombWeight_apply (wt : Ω → k) (A : I → (Ω →₀ k)) (i : I) :
    linearCombWeight wt A i = (A i).sum fun ω a ↦ a * wt ω := rfl

/-- Finitely supported $k$-linear combination of operators
$\overline{\mathrm{op}}_i = \sum_{\omega \in \Omega} a_{i,\omega} \mathrm{op}_\omega$. -/
def linearCombOp {V : Type*} [AddCommGroup V] [Module k V]
    (op : Ω → V →ₗ[k] V) (A : I → (Ω →₀ k)) (i : I) : V →ₗ[k] V :=
  (A i).sum fun ω a ↦ a • op ω

lemma linearCombOp_def {V : Type*} [AddCommGroup V] [Module k V]
    (op : Ω → V →ₗ[k] V) (A : I → (Ω →₀ k)) (i : I) :
    linearCombOp op A i = ((A i).sum fun ω a ↦ a • op ω) := rfl

@[simp, grind =]
lemma linearCombOp_apply {V : Type*} [AddCommGroup V] [Module k V]
    (op : Ω → V →ₗ[k] V) (A : I → (Ω →₀ k)) (i : I) (v : V) :
    linearCombOp op A i v = (A i).sum fun ω a ↦ a • op ω v :=
  map_finsuppSum (LinearMap.applyₗ v) (A i) fun ω a ↦ a • op ω

end LinearCombinations

end Papers.arxiv_2504_16643

end

public section

namespace Papers.arxiv_2504_16643

section LinearCombinationsProofs

variable {k Ω I : Type*} [CommRing k]

private lemma smul_comm_of_tower {R M : Type*} [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (c : k) (r : R) (m : M) : c • (r • m) = r • (c • m) := by
  rw [← IsScalarTower.algebraMap_smul R c, ← mul_smul, Algebra.commutes, mul_smul,
    IsScalarTower.algebraMap_smul]

private lemma single_linearComb_smul_op {R M : Type*} [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (f g : Ω →₀ k) (x : R) (m : M) :
    (f.sum fun α a ↦ a • P α x) • (g.sum fun β b ↦ b • mOp β m) =
      (f.sum fun α a ↦ a • mOp α (x • (g.sum fun β b ↦ b • mOp β m))) +
      (g.sum fun β b ↦ b • mOp β ((f.sum fun α a ↦ a • P α x) • m)) +
      (g.sum fun β b ↦ b * wt β) • (f.sum fun α a ↦ a • mOp α (x • m)) +
      (f.sum fun α a ↦ a * wt α) • (g.sum fun β b ↦ b • mOp β (x • m)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    have hsumP : ∀ r : R, ((f₁ + f₂).sum fun α a ↦ a • P α r) =
        (f₁.sum fun α a ↦ a • P α r) + (f₂.sum fun α a ↦ a • P α r) :=
      fun _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _)
    have hsumM : ∀ u : M, ((f₁ + f₂).sum fun α a ↦ a • mOp α u) =
        (f₁.sum fun α a ↦ a • mOp α u) + (f₂.sum fun α a ↦ a • mOp α u) :=
      fun _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _)
    have hsumW : ((f₁ + f₂).sum fun α a ↦ a * wt α) =
        (f₁.sum fun α a ↦ a * wt α) + (f₂.sum fun α a ↦ a * wt α) :=
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
    have hmid : (g.sum fun β b ↦ b • mOp β (((f₁ + f₂).sum fun α a ↦ a • P α x) • m)) =
        (g.sum fun β b ↦ b • mOp β ((f₁.sum fun α a ↦ a • P α x) • m)) +
        (g.sum fun β b ↦ b • mOp β ((f₂.sum fun α a ↦ a • P α x) • m)) := by
      rw [hsumP, add_smul, ← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [map_add, smul_add]
    rw [hmid, hsumP, add_smul, hf₁, hf₂, hsumM, hsumM, smul_add, hsumW, add_smul]; abel
  | single α a =>
    have hsP : ((Finsupp.single α a).sum fun ω c ↦ c • P ω x) = a • P α x :=
      Finsupp.sum_single_index (zero_smul k _)
    have hsM : ∀ u : M, ((Finsupp.single α a).sum fun ω c ↦ c • mOp ω u) = a • mOp α u :=
      fun _ ↦ Finsupp.sum_single_index (zero_smul k _)
    have hsW : ((Finsupp.single α a).sum fun ω c ↦ c * wt ω) = a * wt α :=
      Finsupp.sum_single_index (zero_mul (wt α))
    rw [hsP, hsM, hsM, hsW]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ =>
      have hsumM : ∀ u : M, ((g₁ + g₂).sum fun β b ↦ b • mOp β u) =
          (g₁.sum fun β b ↦ b • mOp β u) + (g₂.sum fun β b ↦ b • mOp β u) :=
        fun _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _)
      have hsumW : ((g₁ + g₂).sum fun β b ↦ b * wt β) =
          (g₁.sum fun β b ↦ b * wt β) + (g₂.sum fun β b ↦ b * wt β) :=
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      rw [hsumM, smul_add, hg₁, hg₂, smul_add, map_add, smul_add, hsumM, hsumW, add_smul, hsumM,
        smul_add]; abel
    | single β b =>
      have hgM : ∀ u : M, ((Finsupp.single β b).sum fun ω c ↦ c • mOp ω u) = b • mOp β u :=
        fun _ ↦ Finsupp.sum_single_index (zero_smul k _)
      have hgW : ((Finsupp.single β b).sum fun ω c ↦ c * wt ω) = b * wt β :=
        Finsupp.sum_single_index (zero_mul (wt β))
      rw [hgM, hgM, hgM, hgW]
      have hL : (a • P α x) • (b • mOp β m) = (a * b) • (P α x • mOp β m) := by
        rw [smul_assoc, ← smul_comm_of_tower b (P α x), smul_smul]
      have h1 : a • mOp α (x • b • mOp β m) = (a * b) • mOp α (x • mOp β m) := by
        rw [← smul_comm_of_tower b x, map_smul (mOp α), smul_smul]
      have h2 : b • mOp β ((a • P α x) • m) = (a * b) • mOp β (P α x • m) := by
        rw [smul_assoc a (P α x) m, map_smul (mOp β), smul_smul, mul_comm b a]
      have h3 : (b * wt β) • a • mOp α (x • m) = (a * b) • wt β • mOp α (x • m) := by
        rw [smul_smul, mul_right_comm b (wt β) a, mul_comm b a, ← mul_smul]
      have h4 : (a * wt α) • b • mOp β (x • m) = (a * b) • wt α • mOp β (x • m) := by
        rw [smul_smul, mul_right_comm a (wt α) b, ← mul_smul]
      rw [hL, h1, h2, h3, h4, hM α β x m, smul_add, smul_add, smul_add]

/-- Finitely supported $k$-linear combinations of the operators on a left $(R, P_\Omega)$-module
preserve the left multiple Rota–Baxter module structure with adjusted weights `linearCombWeight`. -/
theorem IsLeftMRBModule.linearComb {R M : Type*} [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (A : I → (Ω →₀ k)) :
    IsLeftMRBModule (linearCombWeight wt A) (linearCombOp P A) (linearCombOp mOp A) := by
  intro i j x m
  simp only [linearCombOp_apply, linearCombWeight_apply]
  exact single_linearComb_smul_op hM (A i) (A j) x m

/-- Finitely supported $k$-linear combinations of the operators on a multiple Rota–Baxter algebra
form a multiple Rota–Baxter algebra of pair weight
`(linearCombWeight wt A, linearCombWeight wt A)`. -/
theorem IsMultipleRotaBaxterAlgebra.linearComb {R : Type*} [Ring R] [Algebra k R]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) (A : I → (Ω →₀ k)) :
    IsMultipleRotaBaxterAlgebra (linearCombWeight wt A) (linearCombOp P A) :=
  hP.isLeftMRBModule_self.linearComb A

end LinearCombinationsProofs

end Papers.arxiv_2504_16643

end

@[expose] public section

namespace Papers.arxiv_2504_16643

/-! ### Right multiple Rota–Baxter modules and multiple Rota–Baxter bimodules -/

section RightMRBModules

variable {k Ω R M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]

/-- A right $R$-module $M$ (modeled canonically via `Module Rᵐᵒᵖ M`, where `MulOpposite.op x • m`
denotes $m x$) equipped with $k$-linear operators $m_{\mathrm{op}} : \Omega \to (M \to_k M)$ is a
right $(R, P_\Omega)$-module of pair weight $(\mathrm{wt}, \mathrm{wt})$ if
$m_{\mathrm{op},\beta}(m P_\alpha(x)) = m_{\mathrm{op},\beta}(m_{\mathrm{op},\alpha}(m) x)
+ m_{\mathrm{op},\beta}(m) P_\alpha(x) + \mathrm{wt}_\beta (m_{\mathrm{op},\alpha}(m) x)
+ \mathrm{wt}_\alpha (m_{\mathrm{op},\beta}(m) x)$
for all $\alpha, \beta \in \Omega$, $x \in R$, and $m \in M$. -/
def IsRightMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Prop :=
  ∀ α β : Ω, ∀ (x : R) (m : M), mOp β (MulOpposite.op (P α x) • m) =
    mOp β (MulOpposite.op x • mOp α m) + MulOpposite.op (P α x) • mOp β m +
      wt β • (MulOpposite.op x • mOp α m) + wt α • (MulOpposite.op x • mOp β m)

lemma isRightMRBModule_def (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsRightMRBModule wt P mOp = (∀ α β : Ω, ∀ (x : R) (m : M),
      mOp β (MulOpposite.op (P α x) • m) =
        mOp β (MulOpposite.op x • mOp α m) + MulOpposite.op (P α x) • mOp β m +
          wt β • (MulOpposite.op x • mOp α m) + wt α • (MulOpposite.op x • mOp β m)) := rfl

@[simp, grind =]
lemma isRightMRBModule_iff (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsRightMRBModule wt P mOp ↔ ∀ α β : Ω, ∀ (x : R) (m : M),
      mOp β (MulOpposite.op (P α x) • m) =
        mOp β (MulOpposite.op x • mOp α m) + MulOpposite.op (P α x) • mOp β m +
          wt β • (MulOpposite.op x • mOp α m) + wt α • (MulOpposite.op x • mOp β m) := Iff.rfl

lemma IsRightMRBModule.op_smul {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsRightMRBModule wt P mOp) (α β : Ω) (x : R) (m : M) :
    mOp β (MulOpposite.op (P α x) • m) =
      mOp β (MulOpposite.op x • mOp α m) + MulOpposite.op (P α x) • mOp β m +
        wt β • (MulOpposite.op x • mOp α m) + wt α • (MulOpposite.op x • mOp β m) := hM α β x m

end RightMRBModules

section RightOperatedPredicates

variable {k Ω R M N : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]

/-- A right $R$-module homomorphism $f : M \to_{R^{\mathrm{op}}} N$ is a right
$(R, P_\Omega)$-module homomorphism if it intertwines $m_{\mathrm{op},\omega}$ and
$n_{\mathrm{op},\omega}$ for every $\omega \in \Omega$. -/
def IsRightMRBHom (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[Rᵐᵒᵖ] N) : Prop :=
  ∀ ω : Ω, ∀ m : M, f (mOp ω m) = nOp ω (f m)

lemma isRightMRBHom_def (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[Rᵐᵒᵖ] N) :
    IsRightMRBHom mOp nOp f = (∀ ω : Ω, ∀ m : M, f (mOp ω m) = nOp ω (f m)) := rfl

@[simp, grind =]
lemma isRightMRBHom_iff (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (f : M →ₗ[Rᵐᵒᵖ] N) :
    IsRightMRBHom mOp nOp f ↔ ∀ ω : Ω, ∀ m : M, f (mOp ω m) = nOp ω (f m) := Iff.rfl

/-- A right $R$-submodule $S \subseteq M$ is a right $(R, P_\Omega)$-submodule if
$m_{\mathrm{op},\omega}(S) \subseteq S$ for every $\omega \in \Omega$. -/
def IsRightMRBSubmodule (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M) : Prop :=
  ∀ ω : Ω, ∀ x ∈ S, mOp ω x ∈ S

lemma isRightMRBSubmodule_def (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M) :
    IsRightMRBSubmodule mOp S = (∀ ω : Ω, ∀ x ∈ S, mOp ω x ∈ S) := rfl

@[simp, grind =]
lemma isRightMRBSubmodule_iff (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M) :
    IsRightMRBSubmodule mOp S ↔ ∀ ω : Ω, ∀ x ∈ S, mOp ω x ∈ S := Iff.rfl

end RightOperatedPredicates

section RightMRBMorphisms

/-- Bundled homomorphism of right $\Omega$-operated $R$-modules (and in particular of right
$(R, P_\Omega)$-modules): a right $R$-linear map $f : M \to_{R^{\mathrm{op}}} N$ commuting with
$m_{\mathrm{op}}$ and $n_{\mathrm{op}}$. -/
structure RightMRBHom {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) extends M →ₗ[Rᵐᵒᵖ] N where
  /-- Intertwining property $f(m_{\mathrm{op},\omega}(m)) = n_{\mathrm{op},\omega}(f(m))$. -/
  map_op' : ∀ ω : Ω, ∀ m : M, toFun (mOp ω m) = nOp ω (toFun m)

namespace RightMRBHom

variable {k Ω R M N L D : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
  [AddCommGroup L] [Module k L] [Module Rᵐᵒᵖ L] [AddCommGroup D] [Module k D] [Module Rᵐᵒᵖ D]
  {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} {lOp : Ω → L →ₗ[k] L} {dOp : Ω → D →ₗ[k] D}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : RightMRBHom R mOp nOp → M →ₗ[Rᵐᵒᵖ] N)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for `RightMRBHom`. -/
instance instFunLike : FunLike (RightMRBHom R mOp nOp) M N where
  coe f := f.toFun
  coe_injective _ _ h := by exact toLinearMap_injective (LinearMap.ext (congr_fun h))

/-- `LinearMapClass` instance over $R^{\mathrm{op}}$ for `RightMRBHom`. -/
instance instLinearMapClass : LinearMapClass (RightMRBHom R mOp nOp) Rᵐᵒᵖ M N where
  map_add f := by exact f.map_add'
  map_smulₛₗ f := by exact f.map_smul'

/-- Coercion of a `RightMRBHom` to its underlying $R^{\mathrm{op}}$-linear map. -/
instance instCoeOutLinearMap : CoeOut (RightMRBHom R mOp nOp) (M →ₗ[Rᵐᵒᵖ] N) where
  coe := toLinearMap

/-- Two bundled right multiple Rota–Baxter module homomorphisms are equal if they agree pointwise.
-/
@[ext]
theorem ext {f g : RightMRBHom R mOp nOp} (h : ∀ m : M, f m = g m) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_toLinearMap (f : RightMRBHom R mOp nOp) : ⇑f.toLinearMap = ⇑f := rfl
@[simp, grind =]
lemma toLinearMap_apply (f : RightMRBHom R mOp nOp) (m : M) : f.toLinearMap m = f m := rfl
@[simp, grind =]
lemma mk_apply (f : M →ₗ[Rᵐᵒᵖ] N) (hop : ∀ ω m, f (mOp ω m) = nOp ω (f m)) (m : M) :
    (⟨f, hop⟩ : RightMRBHom R mOp nOp) m = f m := rfl
@[simp]
lemma map_op (f : RightMRBHom R mOp nOp) (ω : Ω) (m : M) : f (mOp ω m) = nOp ω (f m) :=
  f.map_op' ω m

/-- Every `RightMRBHom` preserves $k$-scalar multiplication when $M$ and $N$ form scalar towers. -/
@[simp, grind =]
theorem map_smul_of_tower [SMul k Rᵐᵒᵖ] [IsScalarTower k Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ N]
    (f : RightMRBHom R mOp nOp) (c : k) (m : M) : f (c • m) = c • f m :=
  f.toLinearMap.map_smul_of_tower c m

/-- Zero homomorphism of right multiple Rota–Baxter modules. -/
instance instZero : Zero (RightMRBHom R mOp nOp) :=
  ⟨⟨0, by intro ω _; exact (map_zero (nOp ω)).symm⟩⟩
/-- Pointwise addition on `RightMRBHom`. -/
instance instAdd : Add (RightMRBHom R mOp nOp) := ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap, by
  intro ω m; change f (mOp ω m) + g (mOp ω m) = nOp ω (f m + g m)
  rw [f.map_op, g.map_op, map_add]⟩⟩
/-- Pointwise negation on `RightMRBHom`. -/
instance instNeg : Neg (RightMRBHom R mOp nOp) := ⟨fun f ↦ ⟨-f.toLinearMap, by
  intro ω m; change -f (mOp ω m) = nOp ω (-f m); rw [f.map_op, map_neg]⟩⟩
/-- Pointwise subtraction on `RightMRBHom`. -/
instance instSub : Sub (RightMRBHom R mOp nOp) := ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap, by
  intro ω m; change f (mOp ω m) - g (mOp ω m) = nOp ω (f m - g m)
  rw [f.map_op, g.map_op, map_sub]⟩⟩
/-- Natural-number scalar multiplication on `RightMRBHom`. -/
instance instSMulNat : SMul ℕ (RightMRBHom R mOp nOp) := ⟨fun n f ↦ ⟨n • f.toLinearMap, by
  intro ω m; change n • f (mOp ω m) = nOp ω (n • f m); rw [f.map_op, map_nsmul]⟩⟩
/-- Integer scalar multiplication on `RightMRBHom`. -/
instance instSMulInt : SMul ℤ (RightMRBHom R mOp nOp) := ⟨fun z f ↦ ⟨z • f.toLinearMap, by
  intro ω m; change z • f (mOp ω m) = nOp ω (z • f m); rw [f.map_op, map_zsmul]⟩⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : RightMRBHom R mOp nOp) m = 0 := rfl
@[simp, grind =]
lemma add_apply (f g : RightMRBHom R mOp nOp) (m : M) : (f + g) m = f m + g m := rfl
@[simp, grind =] lemma neg_apply (f : RightMRBHom R mOp nOp) (m : M) : (-f) m = -f m := rfl
@[simp, grind =]
lemma sub_apply (f g : RightMRBHom R mOp nOp) (m : M) : (f - g) m = f m - g m := rfl
@[simp, grind =]
lemma nsmul_apply (n : ℕ) (f : RightMRBHom R mOp nOp) (m : M) : (n • f) m = n • f m := rfl
@[simp, grind =]
lemma zsmul_apply (z : ℤ) (f : RightMRBHom R mOp nOp) (m : M) : (z • f) m = z • f m := rfl

/-- Additive abelian group structure on `RightMRBHom R mOp nOp`. -/
instance instAddCommGroup : AddCommGroup (RightMRBHom R mOp nOp) :=
  toLinearMap_injective.addCommGroup toLinearMap (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)

/-- Pointwise $k$-scalar multiplication on `RightMRBHom R mOp nOp` over a $k$-algebra $R$. -/
instance instModule [Algebra k R] [IsScalarTower k Rᵐᵒᵖ N] : Module k (RightMRBHom R mOp nOp) where
  smul c f :=
    { toFun := fun m ↦ c • f m
      map_add' := by intro x y; rw [map_add, smul_add]
      map_smul' := by
        intro r m; simp only [RingHom.id_apply, map_smul]
        rw [← IsScalarTower.algebraMap_smul Rᵐᵒᵖ c, ← mul_smul, Algebra.commutes, mul_smul,
          IsScalarTower.algebraMap_smul]
      map_op' := by intro ω m; rw [f.map_op, map_smul] }
  one_smul f := by exact ext fun m ↦ one_smul k (f m)
  mul_smul c₁ c₂ f := by exact ext fun m ↦ mul_smul c₁ c₂ (f m)
  smul_zero c := by exact ext fun _ ↦ smul_zero c
  smul_add c f g := by exact ext fun m ↦ smul_add c (f m) (g m)
  add_smul c₁ c₂ f := by exact ext fun m ↦ add_smul c₁ c₂ (f m)
  zero_smul f := by exact ext fun m ↦ zero_smul k (f m)

@[simp, grind =]
lemma smul_apply [Algebra k R] [IsScalarTower k Rᵐᵒᵖ N] (c : k) (f : RightMRBHom R mOp nOp)
    (m : M) : (c • f) m = c • f m := rfl

variable (R mOp) in
/-- Identity homomorphism of a right multiple Rota–Baxter module. -/
def id : RightMRBHom R mOp mOp := ⟨LinearMap.id, by intro _ _; rfl⟩
@[simp, grind =] lemma id_apply (m : M) : id R mOp m = m := rfl

/-- Composition of bundled right multiple Rota–Baxter module homomorphisms. -/
def comp (g : RightMRBHom R nOp lOp) (f : RightMRBHom R mOp nOp) : RightMRBHom R mOp lOp :=
  ⟨g.toLinearMap.comp f.toLinearMap, by
    intro ω m; change g (f (mOp ω m)) = lOp ω (g (f m)); rw [f.map_op, g.map_op]⟩
@[simp, grind =]
lemma comp_apply (g : RightMRBHom R nOp lOp) (f : RightMRBHom R mOp nOp) (m : M) :
    (g.comp f) m = g (f m) := rfl

/-- Associativity of composition for `RightMRBHom`. -/
theorem comp_assoc (h : RightMRBHom R lOp dOp) (g : RightMRBHom R nOp lOp)
    (f : RightMRBHom R mOp nOp) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp, grind =]
theorem id_comp (f : RightMRBHom R mOp nOp) : (id R nOp).comp f = f := ext fun _ ↦ rfl
@[simp, grind =]
theorem comp_id (f : RightMRBHom R mOp nOp) : f.comp (id R mOp) = f := ext fun _ ↦ rfl

end RightMRBHom

/-- Bundled isomorphism of right $\Omega$-operated $R$-modules (and in particular of right
$(R, P_\Omega)$-modules): an $R^{\mathrm{op}}$-linear equivalence commuting with $m_{\mathrm{op}}$
and $n_{\mathrm{op}}$. -/
structure RightMRBEquiv {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) extends M ≃ₗ[Rᵐᵒᵖ] N where
  /-- Intertwining property $e(m_{\mathrm{op},\omega}(m)) = n_{\mathrm{op},\omega}(e(m))$. -/
  map_op' : ∀ ω : Ω, ∀ m : M, toFun (mOp ω m) = nOp ω (toFun m)

namespace RightMRBEquiv

variable {k Ω R M N L : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
  [AddCommGroup L] [Module k L] [Module Rᵐᵒᵖ L]
  {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} {lOp : Ω → L →ₗ[k] L}

lemma toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : RightMRBEquiv R mOp nOp → M ≃ₗ[Rᵐᵒᵖ] N)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance for `RightMRBEquiv`. -/
instance instEquivLike : EquivLike (RightMRBEquiv R mOp nOp) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := by exact e.left_inv
  right_inv e := by exact e.right_inv
  coe_injective' _ _ h _ := by exact toLinearEquiv_injective (LinearEquiv.ext (congr_fun h))

/-- `LinearEquivClass` instance over $R^{\mathrm{op}}$ for `RightMRBEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (RightMRBEquiv R mOp nOp) Rᵐᵒᵖ M N where
  map_add e := by exact e.map_add'
  map_smulₛₗ e := by exact e.map_smul'

/-- Two bundled right multiple Rota–Baxter module equivalences are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : RightMRBEquiv R mOp nOp} (h : ∀ m : M, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toLinearEquiv (e : RightMRBEquiv R mOp nOp) : ⇑e.toLinearEquiv = ⇑e :=
  rfl
@[simp, grind =]
lemma toLinearEquiv_apply (e : RightMRBEquiv R mOp nOp) (m : M) : e.toLinearEquiv m = e m := rfl
@[simp]
lemma map_op (e : RightMRBEquiv R mOp nOp) (ω : Ω) (m : M) : e (mOp ω m) = nOp ω (e m) :=
  e.map_op' ω m

/-- Underlying `RightMRBHom` of a `RightMRBEquiv`. -/
def toRightMRBHom (e : RightMRBEquiv R mOp nOp) : RightMRBHom R mOp nOp :=
  ⟨e.toLinearEquiv.toLinearMap, by exact e.map_op'⟩
@[simp, grind =]
lemma toRightMRBHom_apply (e : RightMRBEquiv R mOp nOp) (m : M) : e.toRightMRBHom m = e m := rfl

variable (R mOp) in
/-- Reflexive identity equivalence of a right multiple Rota–Baxter module. -/
def refl : RightMRBEquiv R mOp mOp := ⟨LinearEquiv.refl Rᵐᵒᵖ M, by intro _ _; rfl⟩
@[simp, grind =] lemma refl_apply (m : M) : refl R mOp m = m := rfl

/-- Inverse equivalence of a `RightMRBEquiv`. -/
def symm (e : RightMRBEquiv R mOp nOp) : RightMRBEquiv R nOp mOp :=
  ⟨e.toLinearEquiv.symm, by
    intro ω n; change e.toLinearEquiv.symm (nOp ω n) = mOp ω (e.toLinearEquiv.symm n)
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, toLinearEquiv_apply, e.map_op, ← toLinearEquiv_apply e,
      e.toLinearEquiv.apply_symm_apply]⟩

@[simp, grind =] lemma symm_apply_apply (e : RightMRBEquiv R mOp nOp) (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m
@[simp, grind =] lemma apply_symm_apply (e : RightMRBEquiv R mOp nOp) (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n
/-- The inverse of a `RightMRBEquiv` commutes with the operator families. -/
lemma symm_map_op (e : RightMRBEquiv R mOp nOp) (ω : Ω) (n : N) :
    e.symm (nOp ω n) = mOp ω (e.symm n) := e.symm.map_op ω n

/-- Transitive composition of `RightMRBEquiv` equivalences. -/
def trans (e₁ : RightMRBEquiv R mOp nOp) (e₂ : RightMRBEquiv R nOp lOp) : RightMRBEquiv R mOp lOp :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, by
    intro ω m; change e₂ (e₁ (mOp ω m)) = lOp ω (e₂ (e₁ m)); rw [e₁.map_op, e₂.map_op]⟩
@[simp, grind =]
lemma trans_apply (e₁ : RightMRBEquiv R mOp nOp) (e₂ : RightMRBEquiv R nOp lOp) (m : M) :
    e₁.trans e₂ m = e₂ (e₁ m) := rfl

/-- Construct a `RightMRBEquiv` from a bijective `RightMRBHom`. -/
noncomputable def ofBijective (f : RightMRBHom R mOp nOp) (hf : Function.Bijective f) :
    RightMRBEquiv R mOp nOp := ⟨LinearEquiv.ofBijective f.toLinearMap hf, by exact f.map_op'⟩
@[simp, grind =]
lemma ofBijective_apply (f : RightMRBHom R mOp nOp) (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := rfl

end RightMRBEquiv

end RightMRBMorphisms

section RightQuotientsAndBimodules

variable {k Ω R M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]

/-- Restriction of the operator family $m_{\mathrm{op}}$ to an invariant right $R$-submodule
$S \subseteq M$. -/
def restrictRightSubmoduleOp (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M)
    (hS : IsRightMRBSubmodule mOp S) (ω : Ω) : S →ₗ[k] S where
  toFun x := ⟨mOp ω x.1, by exact hS ω x.1 x.2⟩
  map_add' x y := by exact Subtype.ext (map_add (mOp ω) x.1 y.1)
  map_smul' c x := by exact Subtype.ext (map_smul (mOp ω) c x.1)

@[simp, grind =]
lemma coe_restrictRightSubmoduleOp_apply (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M)
    (hS : IsRightMRBSubmodule mOp S) (ω : Ω) (x : S) :
    (restrictRightSubmoduleOp mOp S hS ω x : M) = mOp ω x := rfl

/-- Any operator-invariant right $R$-submodule of a right $(R, P_\Omega)$-module inherits a right
$(R, P_\Omega)$-module structure. -/
theorem IsRightMRBModule.restrictSubmodule {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hM : IsRightMRBModule wt P mOp)
    {S : Submodule Rᵐᵒᵖ M} (hS : IsRightMRBSubmodule mOp S) :
    IsRightMRBModule wt P (restrictRightSubmoduleOp mOp S hS) :=
  fun α β x m ↦ Subtype.ext (hM α β x m.1)

/-- Induced $k$-linear operator family on the quotient $M / S$ of a right $R$-module by an
operator-invariant right submodule $S$. -/
def quotientRightOp (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M)
    (hS : IsRightMRBSubmodule mOp S) (ω : Ω) : (M ⧸ S) →ₗ[k] (M ⧸ S) :=
  Submodule.mapQ (S.restrictScalars k) (S.restrictScalars k) (mOp ω) (by exact fun x hx ↦ hS ω x hx)

@[simp, grind =]
lemma quotientRightOp_mk (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M)
    (hS : IsRightMRBSubmodule mOp S) (ω : Ω) (m : M) :
    quotientRightOp mOp S hS ω (Submodule.Quotient.mk m) = Submodule.Quotient.mk (mOp ω m) := rfl

/-- The quotient $M / S$ of a right $(R, P_\Omega)$-module by an invariant right submodule $S$ is a
right $(R, P_\Omega)$-module under `quotientRightOp`. -/
theorem IsRightMRBModule.quotient {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsRightMRBModule wt P mOp) {S : Submodule Rᵐᵒᵖ M} (hS : IsRightMRBSubmodule mOp S) :
    IsRightMRBModule wt P (quotientRightOp mOp S hS) := by
  intro α β x q
  induction q using Submodule.Quotient.induction_on with
  | _ m =>
    simp only [quotientRightOp_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    exact congr_arg Submodule.Quotient.mk (hM α β x m)

/-- Canonical quotient projection $M \to M / S$ as a bundled `RightMRBHom`. -/
def quotientMkRightMRBHom (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M)
    (hS : IsRightMRBSubmodule mOp S) : RightMRBHom R mOp (quotientRightOp mOp S hS) :=
  ⟨S.mkQ, by intro _ _; rfl⟩

@[simp, grind =]
lemma quotientMkRightMRBHom_apply (mOp : Ω → M →ₗ[k] M) (S : Submodule Rᵐᵒᵖ M)
    (hS : IsRightMRBSubmodule mOp S) (m : M) :
    quotientMkRightMRBHom mOp S hS m = Submodule.Quotient.mk m := rfl

end RightQuotientsAndBimodules

section Bimodules

/-- Given multiple Rota–Baxter $k$-algebras $(R, P_\Omega)$ and $(R', P'_\Omega)$ of pair weight
$(\mathrm{wt}, \mathrm{wt})$ and an $R$-$R'$-bimodule $M$ over $k$, operator families
$m_L, m_R : \Omega \to (M \to_k M)$ equip $M$ with an $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodule
structure if $(M, m_L)$ is a left $(R, P_\Omega)$-module, $(M, m_R)$ is a right
$(R', P'_\Omega)$-module, $m_R$ commutes with left $R$-multiplication, $m_L$ commutes with right
$R'$-multiplication, and $m_R$ commutes with $m_L$. -/
structure IsMRBBimodule {k Ω R R' M : Type*} [CommRing k]
    [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
    [AddCommGroup M] [Module k M] [Module R M] [Module R'ᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (P' : Ω → R' →ₗ[k] R')
    (mL : Ω → M →ₗ[k] M) (mR : Ω → M →ₗ[k] M) : Prop where
  /-- Left $(R, P_\Omega)$-module condition on $m_L$. -/
  left : IsLeftMRBModule wt P mL
  /-- Right $(R', P'_\Omega)$-module condition on $m_R$. -/
  right : IsRightMRBModule wt P' mR
  /-- Compatibility of $m_R$ with left $R$-multiplication:
  $m_{R,\omega}(r m) = r m_{R,\omega}(m)$. -/
  rightOp_smul_left : ∀ (ω : Ω) (r : R) (m : M), mR ω (r • m) = r • mR ω m
  /-- Compatibility of $m_L$ with right $R'$-multiplication:
  $m_{L,\omega}(m r') = m_{L,\omega}(m) r'$. -/
  leftOp_smul_right : ∀ (ω : Ω) (r' : R') (m : M),
    mL ω (MulOpposite.op r' • m) = MulOpposite.op r' • mL ω m
  /-- Mutual commutativity of right and left operator families:
  $m_{R,\beta}(m_{L,\alpha}(m)) = m_{L,\alpha}(m_{R,\beta}(m))$. -/
  op_comm : ∀ (α β : Ω) (m : M), mR β (mL α m) = mL α (mR β m)

@[simp, grind =]
lemma isMRBBimodule_iff {k Ω R R' M : Type*} [CommRing k]
    [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
    [AddCommGroup M] [Module k M] [Module R M] [Module R'ᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (P' : Ω → R' →ₗ[k] R')
    (mL : Ω → M →ₗ[k] M) (mR : Ω → M →ₗ[k] M) :
    IsMRBBimodule wt P P' mL mR ↔
      IsLeftMRBModule wt P mL ∧ IsRightMRBModule wt P' mR ∧
      (∀ (ω : Ω) (r : R) (m : M), mR ω (r • m) = r • mR ω m) ∧
      (∀ (ω : Ω) (r' : R') (m : M),
        mL ω (MulOpposite.op r' • m) = MulOpposite.op r' • mL ω m) ∧
      (∀ (α β : Ω) (m : M), mR β (mL α m) = mL α (mR β m)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

end Bimodules

end Papers.arxiv_2504_16643

end

public section

namespace Papers.arxiv_2504_16643

/-! ### Non-commutative multi-operator intended-domain benchmarks -/

section Benchmarks

/-- Two-element weight family $\mathrm{wt}(\mathrm{false}) = 1$, $\mathrm{wt}(\mathrm{true}) = 2$
over $\mathbb{Z}$. -/
@[expose] def benchmarkWeight1 : Bool → ℤ
  | false => 1
  | true => 2

@[simp, grind =] lemma benchmarkWeight1_false : benchmarkWeight1 false = 1 := rfl
@[simp, grind =] lemma benchmarkWeight1_true : benchmarkWeight1 true = 2 := rfl

/-- Distinctness of the two weights in `benchmarkWeight1`. -/
theorem benchmarkWeight1_false_ne_true : benchmarkWeight1 false ≠ benchmarkWeight1 true := by
  decide

/-- Non-vanishing of `benchmarkWeight1 false`. -/
theorem benchmarkWeight1_false_ne_zero : benchmarkWeight1 false ≠ 0 := by decide

/-- Two-operator family on the non-commutative $\mathbb{Z}$-algebra
$M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$ given by $P_{\mathrm{false}}(A, B) = (-2A, 0)$ and
$P_{\mathrm{true}}(A, B) = (-4A, 0)$. -/
def benchmarkOp1 : Bool →
    (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) →ₗ[ℤ]
      (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ)
  | b => (-2 * benchmarkWeight1 b) •
      (LinearMap.inl ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)).comp
        (LinearMap.fst ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))

@[simp, grind =]
lemma benchmarkOp1_false_apply (x : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    benchmarkOp1 false x = ((-2 : ℤ) • x.1, 0) := by
  simp only [benchmarkOp1, benchmarkWeight1_false, mul_one, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply, Prod.smul_mk, smul_zero]

@[simp, grind =]
lemma benchmarkOp1_true_apply (x : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    benchmarkOp1 true x = ((-4 : ℤ) • x.1, 0) := by
  have h : (-2 * benchmarkWeight1 true : ℤ) = -4 := rfl
  simp only [benchmarkOp1, h, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.inl_apply, Prod.smul_mk, smul_zero]

/-- `benchmarkOp1` makes $M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$ a multiple Rota–Baxter algebra of
pair weight `(benchmarkWeight1, benchmarkWeight1)` over $\mathbb{Z}$. -/
theorem isMultipleRotaBaxterAlgebra_benchmarkOp1 :
    IsMultipleRotaBaxterAlgebra benchmarkWeight1 benchmarkOp1 := by
  intro α β r₁ r₂
  cases α <;> cases β <;>
    · apply Prod.ext
      · ext i j
        simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply, benchmarkWeight1_false,
          benchmarkWeight1_true, Prod.fst_mul, Prod.fst_add, Prod.smul_fst, smul_mul_assoc,
          mul_smul_comm, smul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · simp

/-- Non-commutativity of the benchmark algebra $M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$. -/
theorem benchmarkAlg1_noncomm :
    ∃ x y : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ, x * y ≠ y * x := by
  refine ⟨(Matrix.single 0 1 1, 0), (Matrix.single 1 0 1, 0), fun h ↦ ?_⟩
  have h00 := congr_arg (fun z ↦ z.1 0 0) h
  simp at h00

/-- The two operators `benchmarkOp1 false` and `benchmarkOp1 true` are distinct. -/
theorem benchmarkOp1_false_ne_true : benchmarkOp1 false ≠ benchmarkOp1 true := by
  intro h
  have h1 := congr_arg (fun f ↦ (f (Matrix.single 0 0 1, 0)).1 0 0) h
  simp at h1

/-- `benchmarkOp1 false` is nonzero. -/
theorem benchmarkOp1_false_ne_zero : benchmarkOp1 false ≠ 0 := by
  intro h
  have h1 := congr_arg (fun f ↦ (f (Matrix.single 0 0 1, 0)).1 0 0) h
  simp at h1

private def liftDualInr (f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ) :
    DualNumber (Matrix (Fin 2) (Fin 2) ℤ) →ₗ[ℤ] DualNumber (Matrix (Fin 2) (Fin 2) ℤ) where
  toFun x := TrivSqZeroExt.inr (f x.fst)
  map_add' x y := by simp only [TrivSqZeroExt.fst_add, map_add, TrivSqZeroExt.inr_add]
  map_smul' c x := by
    simp only [TrivSqZeroExt.fst_smul, map_smul, TrivSqZeroExt.inr_smul, RingHom.id_apply]

@[simp]
private lemma liftDualInr_fst (f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ)
    (x : DualNumber (Matrix (Fin 2) (Fin 2) ℤ)) : (liftDualInr f x).fst = 0 := rfl

@[simp]
private lemma liftDualInr_snd (f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ)
    (x : DualNumber (Matrix (Fin 2) (Fin 2) ℤ)) : (liftDualInr f x).snd = f x.fst := rfl

/-- Left two-operator family on the non-commutative dual-number algebra
$M_2(\mathbb{Z})[\varepsilon]$ defined by $P_{\mathrm{false}}(a + b\varepsilon) = a\varepsilon$ and
$P_{\mathrm{true}}(a + b\varepsilon) = (E_{00} a)\varepsilon$. -/
def benchmarkBimodOpL :
    Bool → DualNumber (Matrix (Fin 2) (Fin 2) ℤ) →ₗ[ℤ] DualNumber (Matrix (Fin 2) (Fin 2) ℤ)
  | false => liftDualInr LinearMap.id
  | true => liftDualInr (LinearMap.mulLeft ℤ (Matrix.single (0 : Fin 2) 0 1))

/-- Right two-operator family on $M_2(\mathbb{Z})[\varepsilon]$ defined by
$m_{R,\mathrm{false}}(a + b\varepsilon) = a\varepsilon$ and
$m_{R,\mathrm{true}}(a + b\varepsilon) = (a E_{11})\varepsilon$. -/
def benchmarkBimodOpR :
    Bool → DualNumber (Matrix (Fin 2) (Fin 2) ℤ) →ₗ[ℤ] DualNumber (Matrix (Fin 2) (Fin 2) ℤ)
  | false => liftDualInr LinearMap.id
  | true => liftDualInr (LinearMap.mulRight ℤ (Matrix.single (1 : Fin 2) 1 1))

/-- `benchmarkBimodOpL` makes $M_2(\mathbb{Z})[\varepsilon]$ a weight-$0$ multiple Rota–Baxter
algebra over $\mathbb{Z}$. -/
theorem isMultipleRotaBaxterAlgebra_benchmarkBimodOpL :
    IsMultipleRotaBaxterAlgebra (0 : Bool → ℤ) benchmarkBimodOpL := by
  intro α β r₁ r₂
  cases α <;> cases β <;> ext <;> simp [benchmarkBimodOpL]

/-- `benchmarkBimodOpL` and `benchmarkBimodOpR` equip $M_2(\mathbb{Z})[\varepsilon]$ with a
multiple Rota–Baxter bimodule structure over itself. -/
theorem isMRBBimodule_benchmark :
    IsMRBBimodule (0 : Bool → ℤ) benchmarkBimodOpL benchmarkBimodOpL
      benchmarkBimodOpL benchmarkBimodOpR where
  left := isMultipleRotaBaxterAlgebra_benchmarkBimodOpL.isLeftMRBModule_self
  right α β x m := by
    cases α <;> cases β <;> ext <;> simp [benchmarkBimodOpL, benchmarkBimodOpR]
  rightOp_smul_left ω r m := by
    cases ω <;> ext <;> simp [benchmarkBimodOpR, smul_eq_mul, Matrix.mul_assoc]
  leftOp_smul_right ω r' m := by
    cases ω <;> ext <;> simp [benchmarkBimodOpL, smul_eq_mul, Matrix.mul_assoc]
  op_comm α β m := by
    cases α <;> cases β <;> ext <;> simp [benchmarkBimodOpL, benchmarkBimodOpR]

/-- Non-commutativity of the benchmark bimodule carrier $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem benchmarkDualMat_noncomm :
    ∃ x y : DualNumber (Matrix (Fin 2) (Fin 2) ℤ), x * y ≠ y * x := by
  refine ⟨TrivSqZeroExt.inl (Matrix.single 0 1 1), TrivSqZeroExt.inl (Matrix.single 1 0 1),
    fun h ↦ ?_⟩
  have h00 := congr_arg (fun z ↦ z.fst 0 0) h
  simp at h00

/-- The two left operators `benchmarkBimodOpL false` and `benchmarkBimodOpL true` are distinct. -/
theorem benchmarkBimodOpL_false_ne_true : benchmarkBimodOpL false ≠ benchmarkBimodOpL true := by
  intro h
  have h1 := congr_arg (fun f ↦ (f (TrivSqZeroExt.inl (Matrix.single 1 1 1))).snd 1 1) h
  simp [benchmarkBimodOpL] at h1

/-- The two right operators `benchmarkBimodOpR false` and `benchmarkBimodOpR true` are distinct. -/
theorem benchmarkBimodOpR_false_ne_true : benchmarkBimodOpR false ≠ benchmarkBimodOpR true := by
  intro h
  have h1 := congr_arg (fun f ↦ (f (TrivSqZeroExt.inl (Matrix.single 0 0 1))).snd 0 0) h
  simp [benchmarkBimodOpR] at h1

end Benchmarks

end Papers.arxiv_2504_16643

end
