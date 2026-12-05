module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, "L-shadowing for the induced hyperspace homeomorphism", arXiv:2512.08677
   (v1), https://arxiv.org/abs/2512.08677. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.GluingOrbit
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Core Definitions for L-Shadowing and Uniform Asymptotic Local Product Structure

This module defines the dynamical notions studied in Antunes, Carvalho, and Cordeiro,
*L-shadowing for the induced hyperspace homeomorphism* (`arXiv:2512.08677v1`), on canonical
`Mathlib` and `PaperLib` carriers (`Homeomorph`, `TopologicalSpace.NonemptyCompacts`,
`Dynamics.stableSet`, `Dynamics.unstableSet`, `Dynamics.localStableSet`,
`Dynamics.localUnstableSet`, `Dynamics.HasTwoSidedShadowing`, `Dynamics.HasCanonicalCoordinates`,
and `Dynamics.IsTwoSidedExpansive`).

## Main declarations

- `Papers.arxiv_2512_08677.IsTwoSidedLimitPseudoOrbit`,
  `Papers.arxiv_2512_08677.TwoSidedLimitShadows`,
  `Papers.arxiv_2512_08677.HasLShadowing`: two-sided $\delta$-limit-pseudo-orbits,
  $\varepsilon$-limit-shadowing, and the L-shadowing property.
- `Papers.arxiv_2512_08677.asympLocalStableSet`,
  `Papers.arxiv_2512_08677.asympLocalUnstableSet`,
  `Papers.arxiv_2512_08677.HasAsympLocalProductStructure`,
  `Papers.arxiv_2512_08677.uniformAsympLPSJet`: asymptotic $\varepsilon$-stable/unstable sets
  $V^s_\varepsilon(x)$, $V^u_\varepsilon(x)$, the asymptotic local-product-structure, and the
  uniform asymptotic local-product-structure sets $\Gamma_{\varepsilon, \underline{k}}(x, y)$.
- `Papers.arxiv_2512_08677.dynamicalBall`,
  `Papers.arxiv_2512_08677.HasUniformLocalContraction`,
  `Papers.arxiv_2512_08677.HasUniformLocalProductStructure`,
  `Papers.arxiv_2512_08677.HasUniformAsympLocalProductStructure`,
  `Papers.arxiv_2512_08677.IsAsymptoticallyExpansive`: dynamical balls $\Gamma_c(x)$,
  uniform contractions on local stable/unstable sets, uniform local-product-structure,
  uniform asymptotic local-product-structure, and asymptotic expansiveness.
- `Papers.arxiv_2512_08677.localStableContinuum`,
  `Papers.arxiv_2512_08677.localUnstableContinuum`,
  `Papers.arxiv_2512_08677.IsCwExpansiveWith`, `Papers.arxiv_2512_08677.IsCwExpansive`,
  `Papers.arxiv_2512_08677.HasCwLocalProductStructure`,
  `Papers.arxiv_2512_08677.IsCwHyperbolic`: local stable/unstable continua $C^s_c(x)$,
  $C^u_c(x)$, continuum-wise expansiveness, continuum-wise local-product-structure, and
  continuum-wise hyperbolicity.

## Source correspondence

Corresponds to `PetropolisII__1_.tex` (`arXiv:2512.08677v1`):
- Definition 2.1: `Dynamics.IsTwoSidedPseudoOrbit`, `Dynamics.TwoSidedShadows`,
  `Dynamics.HasTwoSidedShadowing`.
- Definition 2.2: `IsTwoSidedLimitPseudoOrbit`, `TwoSidedLimitShadows`, `HasLShadowing`.
- Definition 2.3: `Dynamics.localStableSet`, `Dynamics.localUnstableSet`, `Dynamics.stableSet`,
  `Dynamics.unstableSet`, `asympLocalStableSet`, `asympLocalUnstableSet`.
- Theorem 1.1: `HasAsympLocalProductStructure`.
- Notation $\Gamma_{\varepsilon, \underline{k}}(x, y)$: `uniformAsympLPSJet`.
- Section 3 definitions: `dynamicalBall`, `HasUniformLocalContraction`,
  `HasUniformLocalProductStructure` (Definition 3.5), `HasUniformAsympLocalProductStructure`,
  `IsAsymptoticallyExpansive`, `localStableContinuum`, `localUnstableContinuum`,
  `IsCwExpansiveWith`, `IsCwExpansive`, `HasCwLocalProductStructure`, `IsCwHyperbolic`.
-/

@[expose] public section

namespace Papers.arxiv_2512_08677

open Filter Topology TopologicalSpace Dynamics

section CofiniteIntHelpers

/-- On `ℤ`, convergence along `Filter.cofinite` is equivalent to simultaneous convergence as
`n → ∞` along `n : ℕ` and `-(n : ℤ)`. -/
theorem tendsto_int_cofinite_iff_nat {α : Type*} [TopologicalSpace α] {g : ℤ → α} {l : α} :
    Tendsto g cofinite (nhds l) ↔
      Tendsto (fun n : ℕ ↦ g (n : ℤ)) atTop (nhds l) ∧
        Tendsto (fun n : ℕ ↦ g (-(n : ℤ))) atTop (nhds l) := by
  rw [tendsto_nhds]
  constructor
  · intro h
    refine ⟨tendsto_nhds.mpr fun U hU hlU ↦ ?_, tendsto_nhds.mpr fun U hU hlU ↦ ?_⟩
    · have hfin : Set.Finite (g ⁻¹' U)ᶜ := mem_cofinite.mp (h U hU hlU)
      obtain ⟨N, hN⟩ := (Set.Finite.image Int.toNat hfin).bddAbove
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      by_contra hmem
      have hle := hN ⟨(n : ℤ), hmem, Int.toNat_natCast n⟩
      omega
    · have hfin : Set.Finite (g ⁻¹' U)ᶜ := mem_cofinite.mp (h U hU hlU)
      obtain ⟨N, hN⟩ := (Set.Finite.image Int.natAbs hfin).bddAbove
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      by_contra hmem
      have hle := hN ⟨-(n : ℤ), hmem, Int.natAbs_neg (n : ℤ)⟩
      omega
  · rintro ⟨hpos, hneg⟩ U hU hlU
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_nhds.mp hpos U hU hlU)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_nhds.mp hneg U hU hlU)
    rw [mem_cofinite]
    refine (Set.finite_Icc (-(N₂ : ℤ)) (N₁ : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_preimage] at hk
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hle : N₂ ≤ k.natAbs := by omega
      have hnegk : -(k.natAbs : ℤ) = k := by omega
      exact hk (hnegk ▸ hN₂ k.natAbs hle)
    · by_contra hgt
      have hle : N₁ ≤ k.toNat := by omega
      have hposk : (k.toNat : ℤ) = k := by omega
      exact hk (hposk ▸ hN₁ k.toNat hle)

end CofiniteIntHelpers

/-! ### L-shadowing and asymptotic local stable/unstable sets -/

section LShadowingDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A bi-infinite sequence $x : \mathbb{Z} \to X$ is a $\delta$-limit-pseudo-orbit of
$f : X \simeq_t X$ if $\delta > 0$, $\mathrm{dist}(f(x_k), x_{k+1}) \le \delta$ for all
$k \in \mathbb{Z}$, and $\mathrm{dist}(f(x_k), x_{k+1}) \to 0$ as $|k| \to \infty$. -/
def IsTwoSidedLimitPseudoOrbit (f : X ≃ₜ X) (δ : ℝ) (x : ℤ → X) : Prop :=
  0 < δ ∧ (∀ k : ℤ, dist (f (x k)) (x (k + 1)) ≤ δ) ∧
    Tendsto (fun k : ℤ ↦ dist (f (x k)) (x (k + 1))) cofinite (nhds 0)

/-- Definitional unfolding of `IsTwoSidedLimitPseudoOrbit`. -/
lemma isTwoSidedLimitPseudoOrbit_def (f : X ≃ₜ X) (δ : ℝ) (x : ℤ → X) :
    IsTwoSidedLimitPseudoOrbit f δ x =
      (0 < δ ∧ (∀ k : ℤ, dist (f (x k)) (x (k + 1)) ≤ δ) ∧
        Tendsto (fun k : ℤ ↦ dist (f (x k)) (x (k + 1))) cofinite (nhds 0)) := rfl

/-- Characterization of `IsTwoSidedLimitPseudoOrbit`. -/
@[simp, grind =]
lemma isTwoSidedLimitPseudoOrbit_iff {f : X ≃ₜ X} {δ : ℝ} {x : ℤ → X} :
    IsTwoSidedLimitPseudoOrbit f δ x ↔
      0 < δ ∧ (∀ k : ℤ, dist (f (x k)) (x (k + 1)) ≤ δ) ∧
        Tendsto (fun k : ℤ ↦ dist (f (x k)) (x (k + 1))) cofinite (nhds 0) := Iff.rfl

/-- A point $z \in X$ $\varepsilon$-limit-shadows $x : \mathbb{Z} \to X$ under $f$ if
$\varepsilon > 0$, $\mathrm{dist}(f^k(z), x_k) \le \varepsilon$ for all $k \in \mathbb{Z}$, and
$\mathrm{dist}(f^k(z), x_k) \to 0$ as $|k| \to \infty$. -/
def TwoSidedLimitShadows (f : X ≃ₜ X) (ε : ℝ) (z : X) (x : ℤ → X) : Prop :=
  0 < ε ∧ (∀ k : ℤ, dist ((f ^ k) z) (x k) ≤ ε) ∧
    Tendsto (fun k : ℤ ↦ dist ((f ^ k) z) (x k)) cofinite (nhds 0)

/-- Definitional unfolding of `TwoSidedLimitShadows`. -/
lemma twoSidedLimitShadows_def (f : X ≃ₜ X) (ε : ℝ) (z : X) (x : ℤ → X) :
    TwoSidedLimitShadows f ε z x =
      (0 < ε ∧ (∀ k : ℤ, dist ((f ^ k) z) (x k) ≤ ε) ∧
        Tendsto (fun k : ℤ ↦ dist ((f ^ k) z) (x k)) cofinite (nhds 0)) := rfl

/-- Characterization of `TwoSidedLimitShadows`. -/
@[simp, grind =]
lemma twoSidedLimitShadows_iff {f : X ≃ₜ X} {ε : ℝ} {z : X} {x : ℤ → X} :
    TwoSidedLimitShadows f ε z x ↔
      0 < ε ∧ (∀ k : ℤ, dist ((f ^ k) z) (x k) ≤ ε) ∧
        Tendsto (fun k : ℤ ↦ dist ((f ^ k) z) (x k)) cofinite (nhds 0) := Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ has the L-shadowing property if for every $\varepsilon > 0$
there exists $\delta > 0$ such that every $\delta$-limit-pseudo-orbit of $f$ is
$\varepsilon$-limit-shadowed by some $z \in X$. -/
def HasLShadowing (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsTwoSidedLimitPseudoOrbit f δ x →
    ∃ z : X, TwoSidedLimitShadows f ε z x

/-- Definitional unfolding of `HasLShadowing`. -/
lemma hasLShadowing_def (f : X ≃ₜ X) :
    HasLShadowing f = (∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsTwoSidedLimitPseudoOrbit f δ x →
      ∃ z : X, TwoSidedLimitShadows f ε z x) := rfl

/-- Characterization of `HasLShadowing`. -/
@[simp, grind =]
lemma hasLShadowing_iff {f : X ≃ₜ X} :
    HasLShadowing f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsTwoSidedLimitPseudoOrbit f δ x →
      ∃ z : X, TwoSidedLimitShadows f ε z x := Iff.rfl

/-- The asymptotic $\varepsilon$-stable set $V^s_\varepsilon(x) = W^s(x) \cap W^s_\varepsilon(x)$.
-/
def asympLocalStableSet (f : X ≃ₜ X) (ε : ℝ) (x : X) : Set X :=
  stableSet f x ∩ localStableSet f ε x

/-- Definitional unfolding of `asympLocalStableSet`. -/
lemma asympLocalStableSet_def (f : X ≃ₜ X) (ε : ℝ) (x : X) :
    asympLocalStableSet f ε x = stableSet f x ∩ localStableSet f ε x := rfl

/-- Membership characterization for `asympLocalStableSet`. -/
@[simp, grind =]
lemma mem_asympLocalStableSet_iff {f : X ≃ₜ X} {ε : ℝ} {x y : X} :
    y ∈ asympLocalStableSet f ε x ↔ y ∈ stableSet f x ∧ y ∈ localStableSet f ε x := Iff.rfl

/-- The asymptotic $\varepsilon$-unstable set $V^u_\varepsilon(x) = W^u(x) \cap W^u_\varepsilon(x)$.
-/
def asympLocalUnstableSet (f : X ≃ₜ X) (ε : ℝ) (x : X) : Set X :=
  unstableSet f x ∩ localUnstableSet f ε x

/-- Definitional unfolding of `asympLocalUnstableSet`. -/
lemma asympLocalUnstableSet_def (f : X ≃ₜ X) (ε : ℝ) (x : X) :
    asympLocalUnstableSet f ε x = unstableSet f x ∩ localUnstableSet f ε x := rfl

/-- Membership characterization for `asympLocalUnstableSet`. -/
@[simp, grind =]
lemma mem_asympLocalUnstableSet_iff {f : X ≃ₜ X} {ε : ℝ} {x y : X} :
    y ∈ asympLocalUnstableSet f ε x ↔ y ∈ unstableSet f x ∧ y ∈ localUnstableSet f ε x := Iff.rfl

/-- Asymptotic $\varepsilon$-unstable sets of $f$ coincide with asymptotic $\varepsilon$-stable
sets of $f^{-1}$. -/
theorem asympLocalUnstableSet_eq_asympLocalStableSet_symm (f : X ≃ₜ X) (ε : ℝ) (x : X) :
    asympLocalUnstableSet f ε x = asympLocalStableSet f.symm ε x := by
  rw [asympLocalUnstableSet_def, asympLocalStableSet_def, unstableSet_eq_stableSet_symm,
    localUnstableSet_eq_localStableSet_symm]

/-- Monotonicity of `asympLocalStableSet` in the radius $\varepsilon$. -/
theorem asympLocalStableSet_mono {f : X ≃ₜ X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    asympLocalStableSet f ε₁ x ⊆ asympLocalStableSet f ε₂ x :=
  Set.inter_subset_inter_right _ (localStableSet_mono hε x)

/-- Monotonicity of `asympLocalUnstableSet` in the radius $\varepsilon$. -/
theorem asympLocalUnstableSet_mono {f : X ≃ₜ X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    asympLocalUnstableSet f ε₁ x ⊆ asympLocalUnstableSet f ε₂ x :=
  Set.inter_subset_inter_right _ (localUnstableSet_mono hε x)

/-- A homeomorphism $f : X \simeq_t X$ satisfies the asymptotic local-product-structure if for
every $\varepsilon > 0$ there exists $\delta > 0$ such that $\mathrm{dist}(x, y) \le \delta$ implies
$V^s_\varepsilon(x) \cap V^u_\varepsilon(y) \neq \emptyset$. -/
def HasAsympLocalProductStructure (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y ≤ δ →
    (asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y).Nonempty

/-- Definitional unfolding of `HasAsympLocalProductStructure`. -/
lemma hasAsympLocalProductStructure_def (f : X ≃ₜ X) :
    HasAsympLocalProductStructure f = (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y ≤ δ →
      (asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y).Nonempty) := rfl

/-- Characterization of `HasAsympLocalProductStructure`. -/
@[simp, grind =]
lemma hasAsympLocalProductStructure_iff {f : X ≃ₜ X} :
    HasAsympLocalProductStructure f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y ≤ δ →
      (asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y).Nonempty := Iff.rfl

/-- The uniform asymptotic local-product-structure set $\Gamma_{\varepsilon, \underline{k}}(x, y)$
consisting of points $z \in V^s_\varepsilon(x) \cap V^u_\varepsilon(y)$ satisfying
$f^{k_r}(z) \in V^s_r(f^{k_r}(x))$ and $f^{-k_r}(z) \in V^u_r(f^{-k_r}(y))$ for every $r > 0$. -/
def uniformAsympLPSJet (f : X ≃ₜ X) (ε : ℝ) (k : ℝ → ℕ) (x y : X) : Set X :=
  {z ∈ asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y |
    ∀ r > 0, (f ^ (k r : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (k r : ℤ)) x) ∧
      (f ^ (-(k r : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(k r : ℤ))) y)}

/-- Definitional unfolding of `uniformAsympLPSJet`. -/
lemma uniformAsympLPSJet_def (f : X ≃ₜ X) (ε : ℝ) (k : ℝ → ℕ) (x y : X) :
    uniformAsympLPSJet f ε k x y =
      {z ∈ asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y |
        ∀ r > 0, (f ^ (k r : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (k r : ℤ)) x) ∧
          (f ^ (-(k r : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(k r : ℤ))) y)} := rfl

/-- Membership characterization for `uniformAsympLPSJet`. -/
@[simp, grind =]
lemma mem_uniformAsympLPSJet_iff {f : X ≃ₜ X} {ε : ℝ} {k : ℝ → ℕ} {x y z : X} :
    z ∈ uniformAsympLPSJet f ε k x y ↔
      z ∈ asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y ∧
        ∀ r > 0, (f ^ (k r : ℤ)) z ∈ asympLocalStableSet f r ((f ^ (k r : ℤ)) x) ∧
          (f ^ (-(k r : ℤ))) z ∈ asympLocalUnstableSet f r ((f ^ (-(k r : ℤ))) y) := Iff.rfl

end LShadowingDefs

/-! ### Section 3 definitions: expansiveness, uniform contractions, and cw-hyperbolicity -/

section ExamplesDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- The dynamical ball $\Gamma_c(x) = W^u_c(x) \cap W^s_c(x)$ of radius $c$ around $x$. -/
def dynamicalBall (f : X ≃ₜ X) (c : ℝ) (x : X) : Set X :=
  localUnstableSet f c x ∩ localStableSet f c x

/-- Definitional unfolding of `dynamicalBall`. -/
lemma dynamicalBall_def (f : X ≃ₜ X) (c : ℝ) (x : X) :
    dynamicalBall f c x = localUnstableSet f c x ∩ localStableSet f c x := rfl

/-- Membership characterization for `dynamicalBall`. -/
@[simp, grind =]
lemma mem_dynamicalBall_iff {f : X ≃ₜ X} {c : ℝ} {x y : X} :
    y ∈ dynamicalBall f c x ↔ ∀ k : ℤ, dist ((f ^ k) x) ((f ^ k) y) ≤ c := by
  simp only [dynamicalBall, Set.mem_inter_iff, mem_localUnstableSet_iff, mem_localStableSet_iff]
  refine ⟨fun ⟨hu, hs⟩ k ↦ ?_, fun hall ↦ ⟨fun n ↦ hall (-(n : ℤ)), fun n ↦ hall (n : ℤ)⟩⟩
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast] using hs n
  | negSucc n => simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using hu (n + 1)

/-- Two-sided metric expansivity with constant $c > 0$ holds if and only if $\Gamma_c(x) = \{x\}$
for every $x \in X$. -/
theorem isTwoSidedExpansiveWith_iff_dynamicalBall_eq_singleton {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveWith c f ↔ 0 < c ∧ ∀ x : X, dynamicalBall f c x = {x} := by
  rw [isTwoSidedExpansiveWith_iff]
  refine and_congr_right fun hc ↦ ⟨fun hexp x ↦ ?_, fun hball x y hall ↦ ?_⟩
  · ext y
    simp only [mem_dynamicalBall_iff, Set.mem_singleton_iff]
    exact ⟨fun hall ↦ (hexp hall).symm, fun hy k ↦ hy ▸ by simp [hc.le]⟩
  · have hy : y ∈ dynamicalBall f c x := mem_dynamicalBall_iff.mpr hall
    rw [hball x, Set.mem_singleton_iff] at hy
    exact hy.symm

/-- A homeomorphism $f : X \simeq_t X$ has uniform contractions in its local stable/unstable sets
if there exists $\varepsilon > 0$ such that for each $r > 0$ there exists $k_r \in \mathbb{N}$
satisfying $f^n(W^s_\varepsilon(x)) \subseteq W^s_r(f^n(x))$ and
$f^{-n}(W^u_\varepsilon(x)) \subseteq W^u_r(f^{-n}(x))$ for every $x \in X$ and $n \ge k_r$. -/
def HasUniformLocalContraction (f : X ≃ₜ X) : Prop :=
  ∃ ε > 0, ∀ r > 0, ∃ k : ℕ, ∀ x : X, ∀ n ≥ k,
    (f ^ (n : ℤ)) '' localStableSet f ε x ⊆ localStableSet f r ((f ^ (n : ℤ)) x) ∧
      (f ^ (-(n : ℤ))) '' localUnstableSet f ε x ⊆ localUnstableSet f r ((f ^ (-(n : ℤ))) x)

/-- Definitional unfolding of `HasUniformLocalContraction`. -/
lemma hasUniformLocalContraction_def (f : X ≃ₜ X) :
    HasUniformLocalContraction f = (∃ ε > 0, ∀ r > 0, ∃ k : ℕ, ∀ x : X, ∀ n ≥ k,
      (f ^ (n : ℤ)) '' localStableSet f ε x ⊆ localStableSet f r ((f ^ (n : ℤ)) x) ∧
        (f ^ (-(n : ℤ))) '' localUnstableSet f ε x ⊆ localUnstableSet f r ((f ^ (-(n : ℤ))) x)) :=
  rfl

/-- Characterization of `HasUniformLocalContraction`. -/
@[simp, grind =]
lemma hasUniformLocalContraction_iff {f : X ≃ₜ X} :
    HasUniformLocalContraction f ↔ ∃ ε > 0, ∀ r > 0, ∃ k : ℕ, ∀ x : X, ∀ n ≥ k,
      (f ^ (n : ℤ)) '' localStableSet f ε x ⊆ localStableSet f r ((f ^ (n : ℤ)) x) ∧
        (f ^ (-(n : ℤ))) '' localUnstableSet f ε x ⊆ localUnstableSet f r ((f ^ (-(n : ℤ))) x) :=
  Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ has a uniform local-product-structure if for each
$\varepsilon > 0$ there exist $\delta > 0$ and $\underline{k} = (k_r)_{r>0}$ with $k_r \to +\infty$
as $r \to 0^+$ such that $\mathrm{dist}(x, y) < \delta$ implies
$W^s_\varepsilon(x) \cap W^u_\varepsilon(y) \neq \emptyset$ and
$W^s_\varepsilon(x) \cap W^u_\varepsilon(y) \subseteq \Gamma_{\varepsilon, \underline{k}}(x, y)$. -/
def HasUniformLocalProductStructure (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    ∀ x y : X, dist x y < δ →
      (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty ∧
        localStableSet f ε x ∩ localUnstableSet f ε y ⊆ uniformAsympLPSJet f ε k x y

/-- Definitional unfolding of `HasUniformLocalProductStructure`. -/
lemma hasUniformLocalProductStructure_def (f : X ≃ₜ X) :
    HasUniformLocalProductStructure f =
      (∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
        ∀ x y : X, dist x y < δ →
          (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty ∧
            localStableSet f ε x ∩ localUnstableSet f ε y ⊆ uniformAsympLPSJet f ε k x y) := rfl

/-- Characterization of `HasUniformLocalProductStructure`. -/
@[simp, grind =]
lemma hasUniformLocalProductStructure_iff {f : X ≃ₜ X} :
    HasUniformLocalProductStructure f ↔
      ∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
        ∀ x y : X, dist x y < δ →
          (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty ∧
            localStableSet f ε x ∩ localUnstableSet f ε y ⊆ uniformAsympLPSJet f ε k x y := Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ has a uniform asymptotic local-product-structure if for
each $\varepsilon > 0$ there exist $\delta > 0$ and $\underline{k} = (k_r)_{r>0}$ with
$k_r \to +\infty$ as $r \to 0^+$ such that $\mathrm{dist}(x, y) < \delta$ implies
$V^s_\varepsilon(x) \cap V^u_\varepsilon(y) \neq \emptyset$ and
$V^s_\varepsilon(x) \cap V^u_\varepsilon(y) \subseteq \Gamma_{\varepsilon, \underline{k}}(x, y)$. -/
def HasUniformAsympLocalProductStructure (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    ∀ x y : X, dist x y < δ →
      (asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y).Nonempty ∧
        asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y ⊆
          uniformAsympLPSJet f ε k x y

/-- Definitional unfolding of `HasUniformAsympLocalProductStructure`. -/
lemma hasUniformAsympLocalProductStructure_def (f : X ≃ₜ X) :
    HasUniformAsympLocalProductStructure f =
      (∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
        ∀ x y : X, dist x y < δ →
          (asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y).Nonempty ∧
            asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y ⊆
              uniformAsympLPSJet f ε k x y) :=
  rfl

/-- Characterization of `HasUniformAsympLocalProductStructure`. -/
@[simp, grind =]
lemma hasUniformAsympLocalProductStructure_iff {f : X ≃ₜ X} :
    HasUniformAsympLocalProductStructure f ↔
      ∀ ε > 0, ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
        ∀ x y : X, dist x y < δ →
          (asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y).Nonempty ∧
            asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε y ⊆
              uniformAsympLPSJet f ε k x y :=
  Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ is asymptotically expansive if there exists $\varepsilon > 0$
such that $V^s_\varepsilon(x) \cap V^u_\varepsilon(x) = \{x\}$ for every $x \in X$. -/
def IsAsymptoticallyExpansive (f : X ≃ₜ X) : Prop :=
  ∃ ε > 0, ∀ x : X, asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε x = {x}

/-- Definitional unfolding of `IsAsymptoticallyExpansive`. -/
lemma isAsymptoticallyExpansive_def (f : X ≃ₜ X) :
    IsAsymptoticallyExpansive f =
      (∃ ε > 0, ∀ x : X, asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε x = {x}) := rfl

/-- Characterization of `IsAsymptoticallyExpansive`. -/
@[simp, grind =]
lemma isAsymptoticallyExpansive_iff {f : X ≃ₜ X} :
    IsAsymptoticallyExpansive f ↔
      ∃ ε > 0, ∀ x : X, asympLocalStableSet f ε x ∩ asympLocalUnstableSet f ε x = {x} := Iff.rfl

/-- The $c$-stable continuum $C^s_c(x)$, defined as the connected component of $x$ in
$W^s_c(x)$. -/
noncomputable def localStableContinuum (f : X ≃ₜ X) (c : ℝ) (x : X) : Set X :=
  connectedComponentIn (localStableSet f c x) x

/-- Definitional unfolding of `localStableContinuum`. -/
lemma localStableContinuum_def (f : X ≃ₜ X) (c : ℝ) (x : X) :
    localStableContinuum f c x = connectedComponentIn (localStableSet f c x) x := rfl

/-- The $c$-unstable continuum $C^u_c(x)$, defined as the connected component of $x$ in
$W^u_c(x)$. -/
noncomputable def localUnstableContinuum (f : X ≃ₜ X) (c : ℝ) (x : X) : Set X :=
  connectedComponentIn (localUnstableSet f c x) x

/-- Definitional unfolding of `localUnstableContinuum`. -/
lemma localUnstableContinuum_def (f : X ≃ₜ X) (c : ℝ) (x : X) :
    localUnstableContinuum f c x = connectedComponentIn (localUnstableSet f c x) x := rfl

/-- Continuum-wise expansiveness with constant $c > 0$: every dynamical ball $\Gamma_c(x)$ is
totally disconnected. -/
def IsCwExpansiveWith (c : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < c ∧ ∀ x : X, IsTotallyDisconnected (dynamicalBall f c x)

/-- Definitional unfolding of `IsCwExpansiveWith`. -/
lemma isCwExpansiveWith_def (c : ℝ) (f : X ≃ₜ X) :
    IsCwExpansiveWith c f = (0 < c ∧ ∀ x : X, IsTotallyDisconnected (dynamicalBall f c x)) := rfl

/-- Characterization of `IsCwExpansiveWith`. -/
@[simp, grind =]
lemma isCwExpansiveWith_iff {c : ℝ} {f : X ≃ₜ X} :
    IsCwExpansiveWith c f ↔ 0 < c ∧ ∀ x : X, IsTotallyDisconnected (dynamicalBall f c x) := Iff.rfl

/-- Continuum-wise expansiveness: existence of a cw-expansivity constant $c > 0$. -/
def IsCwExpansive (f : X ≃ₜ X) : Prop :=
  ∃ c > 0, IsCwExpansiveWith c f

/-- Definitional unfolding of `IsCwExpansive`. -/
lemma isCwExpansive_def (f : X ≃ₜ X) :
    IsCwExpansive f = ∃ c > 0, IsCwExpansiveWith c f := rfl

/-- Characterization of `IsCwExpansive`. -/
@[simp, grind =]
lemma isCwExpansive_iff {f : X ≃ₜ X} :
    IsCwExpansive f ↔ ∃ c > 0, IsCwExpansiveWith c f := Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ satisfies the cw-local-product-structure if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $\mathrm{dist}(x, y) < \delta$ implies
$C^s_\varepsilon(x) \cap C^u_\varepsilon(y) \neq \emptyset$. -/
def HasCwLocalProductStructure (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
    (localStableContinuum f ε x ∩ localUnstableContinuum f ε y).Nonempty

/-- Definitional unfolding of `HasCwLocalProductStructure`. -/
lemma hasCwLocalProductStructure_def (f : X ≃ₜ X) :
    HasCwLocalProductStructure f = (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      (localStableContinuum f ε x ∩ localUnstableContinuum f ε y).Nonempty) := rfl

/-- Characterization of `HasCwLocalProductStructure`. -/
@[simp, grind =]
lemma hasCwLocalProductStructure_iff {f : X ≃ₜ X} :
    HasCwLocalProductStructure f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      (localStableContinuum f ε x ∩ localUnstableContinuum f ε y).Nonempty := Iff.rfl

/-- A homeomorphism $f : X \simeq_t X$ is continuum-wise hyperbolic (cw-hyperbolic) if it is
continuum-wise expansive and satisfies the cw-local-product-structure. -/
def IsCwHyperbolic (f : X ≃ₜ X) : Prop :=
  IsCwExpansive f ∧ HasCwLocalProductStructure f

/-- Definitional unfolding of `IsCwHyperbolic`. -/
lemma isCwHyperbolic_def (f : X ≃ₜ X) :
    IsCwHyperbolic f = (IsCwExpansive f ∧ HasCwLocalProductStructure f) := rfl

/-- Characterization of `IsCwHyperbolic`. -/
@[simp, grind =]
lemma isCwHyperbolic_iff {f : X ≃ₜ X} :
    IsCwHyperbolic f ↔ IsCwExpansive f ∧ HasCwLocalProductStructure f := Iff.rfl

end ExamplesDefs

end Papers.arxiv_2512_08677
