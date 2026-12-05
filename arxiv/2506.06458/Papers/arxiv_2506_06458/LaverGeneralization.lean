module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Waldemar Hołubowski, Sławomir Kusiński, "On the methods of reduction of some types of
Marczewski-Burstin measurable functions to continuous functions on products of perfect sets",
arXiv:2506.06458 (arXiv:2506.06458v2), https://arxiv.org/abs/2506.06458. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.SetTheory.Descriptive.LaverProduct
public import Papers.arxiv_2506_06458.ContinuousReduction
public import Papers.arxiv_2506_06458.EllentuckReduction

import PaperLib.Topology.Baire.Pettis
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# Generalizations of Laver's Theorem for $(s^\omega)$, $(v^\omega)$, and $(r^\omega)$ Sequences

This module formalizes Section 4 of Hołubowski and Kusiński (`arXiv:2506.06458v2`):

1. **Transport of Laver's theorem to `CubeIdx ⊤`**:
   `laver_continuous_cubeIdx`, `laver_continuous_polish_cubeIdx`, `laver_baireMeasurable_cubeIdx`,
   and `laver_borelMeasurable_cubeIdx` lift the convergence theorems of
   `PaperLib.SetTheory.Descriptive.LaverProduct` from `ℕ`-indexed products to `CubeIdx ⊤`.
2. **Simultaneous continuity reduction for countable sequences**:
   `exists_perfectCube_forall_continuousOn_of_s_measurable`,
   `exists_silverCube_forall_continuousOn_of_v_measurable`, and
   `exists_ellentuckCube_forall_continuousOn_of_r_measurable` simultaneously reduce countable
   sequences of $(s^\omega)$-, $(v^\omega)$-, and stem-preserving $(r^\omega)$-measurable maps to
   continuous restrictions on a single refined cube, combining with Laver's theorem in
   `laver_s_measurable`, `laver_v_measurable`, and `laver_r_measurable`.
3. **Cantor subspace reduction for completely Ramsey sequences & $d \ge 2$ counterexample**:
   `exists_homeomorph_cantor_forall_continuousOn_of_completelyRamsey` and `laver_completelyRamsey`
   construct an explicit Cantor homeomorph $P \subseteq [\omega]^\omega$ on which a sequence of
   completely Ramsey functions is Euclidean-continuous and admits a monotone uniformly convergent
   subsequence, while `exists_isMarczewskiRMeasurable_seq_not_continuousOn_ellentuckCube` exhibits
   a sequence of stem-changing $(r^d)$-measurable maps for $2 \le d \le \omega$ with no common
   Ellentuck continuity cube.
4. **Joint non-vacuity witnesses**:
   Non-degenerate domain witnesses (`ℝ`, `ℕ → Bool`, `InfSubNat`) verify joint satisfiability of
   the main hypotheses.

## Main declarations

- `Papers.arxiv_2506_06458.laver_continuous_cubeIdx`,
  `Papers.arxiv_2506_06458.laver_continuous_polish_cubeIdx`,
  `Papers.arxiv_2506_06458.laver_baireMeasurable_cubeIdx`,
  `Papers.arxiv_2506_06458.laver_borelMeasurable_cubeIdx`
- `Papers.arxiv_2506_06458.exists_perfectCube_forall_continuousOn_of_s_measurable`,
  `Papers.arxiv_2506_06458.exists_perfectCube_forall_continuousOn_of_s_measurable_univ`,
  `Papers.arxiv_2506_06458.laver_s_measurable`
- `Papers.arxiv_2506_06458.exists_silverCube_forall_continuousOn_of_v_measurable`,
  `Papers.arxiv_2506_06458.exists_silverCube_forall_continuousOn_of_v_measurable_univ`,
  `Papers.arxiv_2506_06458.laver_v_measurable`
- `Papers.arxiv_2506_06458.exists_ellentuckCube_forall_continuousOn_of_r_measurable`,
  `Papers.arxiv_2506_06458.exists_ellentuckCube_forall_continuousOn_of_r_measurable_univ`,
  `Papers.arxiv_2506_06458.laver_r_measurable`,
  `Papers.arxiv_2506_06458.exists_isMarczewskiRMeasurable_seq_not_continuousOn_ellentuckCube`
- `Papers.arxiv_2506_06458.exists_homeomorph_cantor_forall_continuousOn_of_completelyRamsey`,
  `Papers.arxiv_2506_06458.laver_completelyRamsey`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 4 (Cited Laver theorem, L723–727): `laver_continuous_cubeIdx`,
  `laver_continuous_polish_cubeIdx`, `laver_baireMeasurable_cubeIdx`,
  `laver_borelMeasurable_cubeIdx`.
- Section 4 (Theorem at L730–734, proof L735–766):
  `exists_perfectCube_forall_continuousOn_of_s_measurable`, `laver_s_measurable`.
- Section 4 (Theorem at L768–772, proof L773–800):
  `exists_silverCube_forall_continuousOn_of_v_measurable`, `laver_v_measurable`.
- Section 4 (Theorem at L802–806, proof L807–830):
  `exists_ellentuckCube_forall_continuousOn_of_r_measurable_univ`,
  `exists_ellentuckCube_forall_continuousOn_of_r_measurable`, `laver_r_measurable`.
- Section 4 (Corollary at L832–837):
  `exists_homeomorph_cantor_forall_continuousOn_of_completelyRamsey`, `laver_completelyRamsey`.

## Formalization Notes

- Section 4 (Theorem at L802–806): when interpreted with stem-changing `IsMarczewskiRMeasurable`
  in dimension $2 \le d \le \omega$, the sequence of indicators of the closed $(r^d_0)$ sets from
  `exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le` admits no Ellentuck $d$-cube on which
  all maps are Euclidean-continuous
  (`exists_isMarczewskiRMeasurable_seq_not_continuousOn_ellentuckCube`); the stem-preserving
  formulation (`IsStemMarczewskiRMeasurable`) recovers the full continuity reduction and Laver
  convergence (`exists_ellentuckCube_forall_continuousOn_of_r_measurable`, `laver_r_measurable`).
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology Descriptive
open scoped Topology Papers.arxiv_2506_06458

section LaverCubeIdxTransport

universe u

private def cubeTopEquiv : CubeIdx ⊤ ≃ ℕ := cubeIdxTopEquiv

private def cubeTopHomeo (X : CubeIdx ⊤ → Type u) [∀ m, TopologicalSpace (X m)] :
    (∀ n : ℕ, X (cubeTopEquiv.symm n)) ≃ₜ (∀ m : CubeIdx ⊤, X m) :=
  Homeomorph.piCongrLeft cubeTopEquiv.symm

private def cubeTopPullbackSet {X : CubeIdx ⊤ → Type u}
    (P₀ : ∀ n : ℕ, Set (X (cubeTopEquiv.symm n))) (m : CubeIdx ⊤) : Set (X m) :=
  cast (congrArg (fun j ↦ Set (X j)) (cubeTopEquiv.symm_apply_apply m)) (P₀ (cubeTopEquiv m))

private lemma mem_cubeTopPullbackSet_symm {X : CubeIdx ⊤ → Type u}
    (P₀ : ∀ n : ℕ, Set (X (cubeTopEquiv.symm n))) (n : ℕ)
    {y : X (cubeTopEquiv.symm n)} :
    y ∈ cubeTopPullbackSet P₀ (cubeTopEquiv.symm n) ↔ y ∈ P₀ n := by
  dsimp only [cubeTopPullbackSet]
  have h1 : cubeTopEquiv (cubeTopEquiv.symm n) = n := cubeTopEquiv.apply_symm_apply n
  have h2 : cubeTopEquiv.symm (cubeTopEquiv (cubeTopEquiv.symm n)) = cubeTopEquiv.symm n :=
    cubeTopEquiv.symm_apply_apply (cubeTopEquiv.symm n)
  have hcast : ∀ (k : ℕ) (hk : k = n) (hsymm : cubeTopEquiv.symm k = cubeTopEquiv.symm n),
      (y ∈ cast (congrArg (fun j ↦ Set (X j)) hsymm) (P₀ k)) ↔ y ∈ P₀ n := by
    rintro k rfl hsymm
    have hproof : hsymm = rfl := Subsingleton.elim _ _
    rw [hproof]
    rfl
  exact hcast (cubeTopEquiv (cubeTopEquiv.symm n)) h1 h2

private lemma cubeTopPullbackSet_props {X : CubeIdx ⊤ → Type u} [∀ m, TopologicalSpace (X m)]
    (P₀ : ∀ n : ℕ, Set (X (cubeTopEquiv.symm n)))
    (Q : ∀ m : CubeIdx ⊤, Set (X m))
    (hP₀ : ∀ n, IsCompact (P₀ n) ∧ Perfect (P₀ n) ∧ (P₀ n).Nonempty ∧
      P₀ n ⊆ Q (cubeTopEquiv.symm n))
    (m : CubeIdx ⊤) :
    IsCompact (cubeTopPullbackSet P₀ m) ∧ Perfect (cubeTopPullbackSet P₀ m) ∧
      (cubeTopPullbackSet P₀ m).Nonempty ∧ cubeTopPullbackSet P₀ m ⊆ Q m := by
  dsimp only [cubeTopPullbackSet]
  have hstep : ∀ (j : CubeIdx ⊤) (hj : j = m) (Pj : Set (X j))
      (hPj : IsCompact Pj ∧ Perfect Pj ∧ Pj.Nonempty ∧ Pj ⊆ Q j),
      IsCompact (cast (congrArg (fun t ↦ Set (X t)) hj) Pj) ∧
        Perfect (cast (congrArg (fun t ↦ Set (X t)) hj) Pj) ∧
        (cast (congrArg (fun t ↦ Set (X t)) hj) Pj).Nonempty ∧
        cast (congrArg (fun t ↦ Set (X t)) hj) Pj ⊆ Q m := by
    rintro j rfl Pj hPj
    exact hPj
  exact hstep (cubeTopEquiv.symm (cubeTopEquiv m)) (cubeTopEquiv.symm_apply_apply m)
    (P₀ (cubeTopEquiv m)) (hP₀ (cubeTopEquiv m))

private lemma cubeTopPullbackSet_props' {X : CubeIdx ⊤ → Type u} [∀ m, TopologicalSpace (X m)]
    (P₀ : ∀ n : ℕ, Set (X (cubeTopEquiv.symm n)))
    (hP₀ : ∀ n, IsCompact (P₀ n) ∧ Perfect (P₀ n) ∧ (P₀ n).Nonempty)
    (m : CubeIdx ⊤) :
    IsCompact (cubeTopPullbackSet P₀ m) ∧ Perfect (cubeTopPullbackSet P₀ m) ∧
      (cubeTopPullbackSet P₀ m).Nonempty := by
  dsimp only [cubeTopPullbackSet]
  have hstep : ∀ (j : CubeIdx ⊤) (hj : j = m) (Pj : Set (X j))
      (hPj : IsCompact Pj ∧ Perfect Pj ∧ Pj.Nonempty),
      IsCompact (cast (congrArg (fun t ↦ Set (X t)) hj) Pj) ∧
        Perfect (cast (congrArg (fun t ↦ Set (X t)) hj) Pj) ∧
        (cast (congrArg (fun t ↦ Set (X t)) hj) Pj).Nonempty := by
    rintro j rfl Pj hPj
    exact hPj
  exact hstep (cubeTopEquiv.symm (cubeTopEquiv m)) (cubeTopEquiv.symm_apply_apply m)
    (P₀ (cubeTopEquiv m)) (hP₀ (cubeTopEquiv m))

/-- Transport of Laver's convergence theorem on perfect cubes from `ℕ`-indexed products to
`CubeIdx ⊤`-indexed products of Polish spaces. -/
theorem laver_continuous_cubeIdx {X : CubeIdx ⊤ → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {Q : ∀ m : CubeIdx ⊤, Set (X m)} (hQ : ∀ m, Perfect (Q m) ∧ (Q m).Nonempty)
    (f : ℕ → (∀ m : CubeIdx ⊤, X m) → unitInterval)
    (hf : ∀ n : ℕ, ContinuousOn (f n) (Set.univ.pi Q)) :
    ∃ (N : InfSubNat) (P : ∀ m : CubeIdx ⊤, Set (X m))
      (g : (∀ m : CubeIdx ⊤, X m) → unitInterval),
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty ∧ P m ⊆ Q m) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  let e := cubeTopHomeo X
  let X₀ : ℕ → Type u := fun n ↦ X (cubeTopEquiv.symm n)
  let Q₀ : ∀ n : ℕ, Set (X₀ n) := fun n ↦ Q (cubeTopEquiv.symm n)
  let f₀ : ℕ → (∀ n : ℕ, X₀ n) → unitInterval := fun n z ↦ f n (e z)
  have he_maps : MapsTo e (Set.univ.pi Q₀) (Set.univ.pi Q) := fun z hz m _ ↦ by
    have hmem : e z (cubeTopEquiv.symm (cubeTopEquiv m)) ∈
        Q (cubeTopEquiv.symm (cubeTopEquiv m)) := by
      have happ : e z (cubeTopEquiv.symm (cubeTopEquiv m)) = z (cubeTopEquiv m) :=
        Homeomorph.piCongrLeft_apply_apply (Y := X) cubeTopEquiv.symm z (cubeTopEquiv m)
      rw [happ]
      exact hz (cubeTopEquiv m) (mem_univ _)
    exact (cubeTopEquiv.symm_apply_apply m) ▸ hmem
  have hf₀ : ∀ n : ℕ, ContinuousOn (f₀ n) (Set.univ.pi Q₀) :=
    fun n ↦ (hf n).comp e.continuous.continuousOn he_maps
  obtain ⟨N, P₀, g₀, hP₀, hg₀, hunif₀, hmono₀⟩ :=
    Descriptive.laver_continuous_perfectCube (X := X₀)
      (fun n ↦ hQ (cubeTopEquiv.symm n)) f₀ hf₀
  let P : ∀ m : CubeIdx ⊤, Set (X m) := cubeTopPullbackSet P₀
  let g : (∀ m : CubeIdx ⊤, X m) → unitInterval := fun x ↦ g₀ (e.symm x)
  have hesymm_maps : MapsTo e.symm (Set.univ.pi P) (Set.univ.pi P₀) := fun x hx n _ ↦ by
    have h1 : x (cubeTopEquiv.symm n) ∈ P₀ n :=
      (mem_cubeTopPullbackSet_symm P₀ n).mp (hx (cubeTopEquiv.symm n) (mem_univ _))
    have happ : e.symm x n = x (cubeTopEquiv.symm n) :=
      congrFun (Homeomorph.piCongrLeft_symm_apply (Y := X) cubeTopEquiv.symm) x |> (congrFun · n)
    exact happ.symm ▸ h1
  have hunif : TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
      (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif₀ ⊢
    intro ε hε
    filter_upwards [hunif₀ ε hε] with k hk x hx
    simpa [f₀, g, e.apply_symm_apply x] using hk (e.symm x) (hesymm_maps hx)
  refine ⟨N, P, g, cubeTopPullbackSet_props P₀ Q hP₀,
    hg₀.comp e.symm.continuous.continuousOn hesymm_maps, hunif, ?_⟩
  rcases hmono₀ with hmono | hanti
  · exact Or.inl fun k₁ k₂ hk x hx ↦ by
      simpa [f₀, e.apply_symm_apply x] using hmono hk (e.symm x) (hesymm_maps hx)
  · exact Or.inr fun k₁ k₂ hk x hx ↦ by
      simpa [f₀, e.apply_symm_apply x] using hanti hk (e.symm x) (hesymm_maps hx)

/-- Whole-space transport of Laver's convergence theorem for continuous maps on `CubeIdx ⊤`
products of nonempty perfect Polish spaces. -/
theorem laver_continuous_polish_cubeIdx {X : CubeIdx ⊤ → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    [∀ m, PerfectSpace (X m)] [∀ m, Nonempty (X m)]
    (f : ℕ → (∀ m : CubeIdx ⊤, X m) → unitInterval) (hf : ∀ n : ℕ, Continuous (f n)) :
    ∃ (N : InfSubNat) (P : ∀ m : CubeIdx ⊤, Set (X m))
      (g : (∀ m : CubeIdx ⊤, X m) → unitInterval),
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  obtain ⟨N, P, g, hP, hg, hunif, hmono⟩ :=
    laver_continuous_cubeIdx (Q := fun _ ↦ Set.univ)
      (fun m ↦ ⟨PerfectSpace.univ_perfect (X m), Set.univ_nonempty⟩)
      f (fun n ↦ (hf n).continuousOn)
  exact ⟨N, P, g, fun m ↦ ⟨(hP m).1, (hP m).2.1, (hP m).2.2.1⟩, hg, hunif, hmono⟩

/-- Transport of Laver's convergence theorem for Baire-measurable functions on `CubeIdx ⊤`
products of nonempty perfect Polish spaces. -/
theorem laver_baireMeasurable_cubeIdx {X : CubeIdx ⊤ → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    [∀ m, PerfectSpace (X m)] [∀ m, Nonempty (X m)]
    (f : ℕ → (∀ m : CubeIdx ⊤, X m) → unitInterval)
    (hf : ∀ (n : ℕ) (U : Set unitInterval), IsOpen U → BaireMeasurableSet (f n ⁻¹' U)) :
    ∃ (N : InfSubNat) (P : ∀ m : CubeIdx ⊤, Set (X m))
      (g : (∀ m : CubeIdx ⊤, X m) → unitInterval),
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  let e := cubeTopHomeo X
  let X₀ : ℕ → Type u := fun n ↦ X (cubeTopEquiv.symm n)
  let f₀ : ℕ → (∀ n : ℕ, X₀ n) → unitInterval := fun n z ↦ f n (e z)
  have hf₀ : ∀ (n : ℕ) (U : Set unitInterval), IsOpen U → BaireMeasurableSet (f₀ n ⁻¹' U) :=
    fun n U hU ↦ e.baireMeasurableSet_preimage.mpr (hf n U hU)
  obtain ⟨N, P₀, g₀, hP₀, hg₀, hunif₀, hmono₀⟩ :=
    Descriptive.laver_baireMeasurable (Q := X₀) f₀ hf₀
  let P : ∀ m : CubeIdx ⊤, Set (X m) := cubeTopPullbackSet P₀
  let g : (∀ m : CubeIdx ⊤, X m) → unitInterval := fun x ↦ g₀ (e.symm x)
  have hesymm_maps : MapsTo e.symm (Set.univ.pi P) (Set.univ.pi P₀) := fun x hx n _ ↦ by
    have h1 : x (cubeTopEquiv.symm n) ∈ P₀ n :=
      (mem_cubeTopPullbackSet_symm P₀ n).mp (hx (cubeTopEquiv.symm n) (mem_univ _))
    have happ : e.symm x n = x (cubeTopEquiv.symm n) :=
      congrFun (Homeomorph.piCongrLeft_symm_apply (Y := X) cubeTopEquiv.symm) x |> (congrFun · n)
    exact happ.symm ▸ h1
  have hunif : TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
      (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif₀ ⊢
    intro ε hε
    filter_upwards [hunif₀ ε hε] with k hk x hx
    simpa [f₀, g, e.apply_symm_apply x] using hk (e.symm x) (hesymm_maps hx)
  refine ⟨N, P, g, cubeTopPullbackSet_props' P₀ hP₀,
    hg₀.comp e.symm.continuous.continuousOn hesymm_maps, hunif, ?_⟩
  rcases hmono₀ with hmono | hanti
  · exact Or.inl fun k₁ k₂ hk x hx ↦ by
      simpa [f₀, e.apply_symm_apply x] using hmono hk (e.symm x) (hesymm_maps hx)
  · exact Or.inr fun k₁ k₂ hk x hx ↦ by
      simpa [f₀, e.apply_symm_apply x] using hanti hk (e.symm x) (hesymm_maps hx)

/-- Transport of Laver's convergence theorem for Borel measurable functions on `CubeIdx ⊤`
products of nonempty perfect Polish Borel spaces. -/
theorem laver_borelMeasurable_cubeIdx {X : CubeIdx ⊤ → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    [∀ m, PerfectSpace (X m)] [∀ m, Nonempty (X m)]
    [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)]
    (f : ℕ → (∀ m : CubeIdx ⊤, X m) → unitInterval) (hf : ∀ n : ℕ, Measurable (f n)) :
    ∃ (N : InfSubNat) (P : ∀ m : CubeIdx ⊤, Set (X m))
      (g : (∀ m : CubeIdx ⊤, X m) → unitInterval),
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) :=
  laver_baireMeasurable_cubeIdx f fun n _ hU ↦ ((hf n) hU.measurableSet).baireMeasurableSet

end LaverCubeIdxTransport

section SequenceContinuityAndLaver

universe u v

private lemma continuousOn_of_finite_disjoint_isClosed_cover_continuousOn
    {Ω : Type u} {Y : Type v} [TopologicalSpace Ω] [TopologicalSpace Y]
    {f : Ω → Y} {Q : Set Ω} {ι : Type*} [Finite ι] {U : ι → Set Ω}
    (hU : ∀ i, IsClosed (U i) ∧ ContinuousOn f (U i)) (hdisj : Pairwise (Disjoint on U))
    (hcov : Q ⊆ ⋃ i, U i) : ContinuousOn f Q := by
  intro x hxQ
  obtain ⟨i, O, hO_open, hxO, hQO⟩ :=
    exists_isOpen_inter_subset_of_finite_disjoint_isClosed_cover
      (fun j ↦ (hU j).1) hdisj hcov hxQ
  have hcw : ContinuousWithinAt f (Q ∩ O) x :=
    ((hU i).2.continuousWithinAt (hQO ⟨hxQ, hxO⟩)).mono hQO
  exact (continuousWithinAt_inter (hO_open.mem_nhds hxO)).mp hcw

/-- **Simultaneous $(s^\omega)$ continuity reduction**: inside any perfect cube $P_0$, any
countable sequence of $(s^\omega)$-measurable functions into a pseudometric space is simultaneously
continuous on a refined perfect cube $P \subseteq P_0$. -/
theorem exists_perfectCube_forall_continuousOn_of_s_measurable
    {X : CubeIdx ⊤ → Type u} [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {Y : Type v} [PseudoMetricSpace Y] (f : ℕ → (∀ m : CubeIdx ⊤, X m) → Y)
    (hf : ∀ n : ℕ, IsMarczewskiSMeasurable (f n))
    {P₀ : Set (∀ m : CubeIdx ⊤, X m)} (hP₀ : P₀ ∈ perfectCubes ⊤ X) :
    ∃ P ∈ perfectCubes ⊤ X, P ⊆ P₀ ∧ ∀ n : ℕ, ContinuousOn (f n) P := by
  obtain ⟨P, hP, hPP₀, hcov⟩ := perfectCube_fusion hP₀
    (Φ := fun n U ↦ ContinuousOn (f n) U) (fun _ _ _ hVU hU ↦ hU.mono hVU)
    fun n U hU _ ↦ exists_perfectCube_subset_continuousOn (hf n) hU
  refine ⟨P, hP, hPP₀, fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, hdisj, hPcov⟩ := hcov n
  exact continuousOn_of_finite_disjoint_isClosed_cover_continuousOn
    (fun i ↦ ⟨(hU i).2.2.1, (hU i).2.2.2⟩) hdisj hPcov

/-- Whole-space specialization of `exists_perfectCube_forall_continuousOn_of_s_measurable` for
products of nonempty perfect Polish spaces. -/
theorem exists_perfectCube_forall_continuousOn_of_s_measurable_univ
    {X : CubeIdx ⊤ → Type u} [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    [∀ m, PerfectSpace (X m)] [∀ m, Nonempty (X m)]
    {Y : Type v} [PseudoMetricSpace Y] (f : ℕ → (∀ m : CubeIdx ⊤, X m) → Y)
    (hf : ∀ n : ℕ, IsMarczewskiSMeasurable (f n)) :
    ∃ P ∈ perfectCubes ⊤ X, ∀ n : ℕ, ContinuousOn (f n) P := by
  obtain ⟨P, hP, -, hcont⟩ := exists_perfectCube_forall_continuousOn_of_s_measurable f hf
    (mem_perfectCubes_iff.mpr (isPerfectCube_univ (d := ⊤) (X := X)))
  exact ⟨P, hP, hcont⟩

/-- **Laver's theorem for $(s^\omega)$-measurable functions**: every sequence of
$(s^\omega)$-measurable functions $f_n : \prod_{m < \omega} X_m \to [0, 1]$ on a product of Polish
spaces refines any perfect cube $\prod_{m < \omega} Q_m$ to compact nonempty perfect subsets
$P_m \subseteq Q_m$ on whose product a subsequence converges monotonically and uniformly to a
continuous limit. -/
theorem laver_s_measurable {X : CubeIdx ⊤ → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    (f : ℕ → (∀ m : CubeIdx ⊤, X m) → unitInterval)
    (hf : ∀ n : ℕ, IsMarczewskiSMeasurable (f n))
    {Q : ∀ m : CubeIdx ⊤, Set (X m)} (hQ : ∀ m, Perfect (Q m) ∧ (Q m).Nonempty) :
    ∃ (N : InfSubNat) (P : ∀ m : CubeIdx ⊤, Set (X m))
      (g : (∀ m : CubeIdx ⊤, X m) → unitInterval),
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty ∧ P m ⊆ Q m) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  have hQ_mem : Set.univ.pi Q ∈ perfectCubes ⊤ X :=
    mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨Q, hQ, rfl⟩)
  obtain ⟨R, hR, hRQ, hcont⟩ := exists_perfectCube_forall_continuousOn_of_s_measurable f hf hQ_mem
  obtain ⟨F, hF, rfl⟩ := isPerfectCube_iff.mp (mem_perfectCubes_iff.mp hR)
  obtain ⟨N, P, g, hP, hg, hunif, hmono⟩ := laver_continuous_cubeIdx hF f hcont
  refine ⟨N, P, g, fun m ↦ ?_, hg, hunif, hmono⟩
  have hPF : P m ⊆ Q m := (hP m).2.2.2.trans fun y hy ↦ by
    choose z hz using fun k ↦ (hF k).2
    have hmem : Function.update z m y ∈ Set.univ.pi F := fun k _ ↦ by
      rcases eq_or_ne k m with rfl | hne <;> [simpa using hy; simp [hne, hz k]]
    simpa using (hRQ hmem) m (mem_univ m)
  exact ⟨(hP m).1, (hP m).2.1, (hP m).2.2.1, hPF⟩

/-- **Simultaneous $(v^\omega)$ continuity reduction**: inside any Silver cube $P_0$, any countable
sequence of $(v^\omega)$-measurable functions into a pseudometric space is simultaneously
continuous on a refined Silver cube $Q \subseteq P_0$. -/
theorem exists_silverCube_forall_continuousOn_of_v_measurable {Y : Type v} [PseudoMetricSpace Y]
    (f : ℕ → (CubeIdx ⊤ → (ℕ → Bool)) → Y) (hf : ∀ n : ℕ, IsMarczewskiVMeasurable (f n))
    {P₀ : Set (CubeIdx ⊤ → (ℕ → Bool))} (hP₀ : P₀ ∈ silverCubes ⊤) :
    ∃ Q ∈ silverCubes ⊤, Q ⊆ P₀ ∧ ∀ n : ℕ, ContinuousOn (f n) Q := by
  obtain ⟨Q, hQ, hQP₀, hcov⟩ := silverCube_fusion hP₀
    (Φ := fun n U ↦ ContinuousOn (f n) U) (fun _ _ _ hVU hU ↦ hU.mono hVU)
    fun n U hU _ ↦ exists_silverCube_subset_continuousOn (hf n) hU
  refine ⟨Q, hQ, hQP₀, fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, hdisj, hQcov⟩ := hcov n
  exact continuousOn_of_finite_disjoint_isClosed_cover_continuousOn
    (fun i ↦ ⟨(hU i).2.2.1, (hU i).2.2.2⟩) hdisj hQcov

/-- Whole-space specialization of `exists_silverCube_forall_continuousOn_of_v_measurable` on
$(2^\omega)^\omega$. -/
theorem exists_silverCube_forall_continuousOn_of_v_measurable_univ
    {Y : Type v} [PseudoMetricSpace Y]
    (f : ℕ → (CubeIdx ⊤ → (ℕ → Bool)) → Y) (hf : ∀ n : ℕ, IsMarczewskiVMeasurable (f n)) :
    ∃ Q ∈ silverCubes ⊤, ∀ n : ℕ, ContinuousOn (f n) Q := by
  obtain ⟨Q, hQ, -, hcont⟩ := exists_silverCube_forall_continuousOn_of_v_measurable f hf
    (mem_silverCubes_iff.mpr (isSilverCube_univ ⊤))
  exact ⟨Q, hQ, hcont⟩

/-- **Laver's theorem for $(v^\omega)$-measurable functions**: every sequence of
$(v^\omega)$-measurable maps $(2^\omega)^\omega \to [0, 1]$ admits a Silver cube $Q \subseteq P_0$
and compact nonempty perfect subsets $P_m$ with $\prod_{m < \omega} P_m \subseteq Q$ on which a
subsequence converges monotonically and uniformly to a continuous limit. -/
theorem laver_v_measurable (f : ℕ → (CubeIdx ⊤ → (ℕ → Bool)) → unitInterval)
    (hf : ∀ n : ℕ, IsMarczewskiVMeasurable (f n))
    {P₀ : Set (CubeIdx ⊤ → (ℕ → Bool))} (hP₀ : P₀ ∈ silverCubes ⊤) :
    ∃ (N : InfSubNat) (Q : Set (CubeIdx ⊤ → (ℕ → Bool)))
      (P : CubeIdx ⊤ → Set (ℕ → Bool)) (g : (CubeIdx ⊤ → (ℕ → Bool)) → unitInterval),
      Q ∈ silverCubes ⊤ ∧ Q ⊆ P₀ ∧
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧ Set.univ.pi P ⊆ Q ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  have : PolishSpace (ℕ → Bool) := inferInstance
  obtain ⟨Q, hQ, hQP₀, hcont⟩ := exists_silverCube_forall_continuousOn_of_v_measurable f hf hP₀
  rcases isSilverCube_iff.mp (mem_silverCubes_iff.mp hQ) with ⟨D, h, hD, rfl⟩
  let Q_fac : CubeIdx ⊤ → Set (ℕ → Bool) := fun m ↦ silverCylinder (D m) (h m)
  obtain ⟨N, P, g, hP, hg, hunif, hmono⟩ := laver_continuous_cubeIdx
    (fun m ↦ silverCylinder_perfect_nonempty (hD m) (h m)) f hcont
  exact ⟨N, Set.univ.pi Q_fac, P, g, hQ, hQP₀,
    fun m ↦ ⟨(hP m).1, (hP m).2.1, (hP m).2.2.1⟩, Set.pi_mono fun m _ ↦ (hP m).2.2.2,
    hg, hunif, hmono⟩

/-- **Simultaneous stem-preserving $(r^\omega)$ continuity reduction**: inside any Ellentuck cube
$\prod_{m < \omega} (s_{0,m}, A_{0,m})^\omega$, any countable sequence of stem-preserving
$(r^\omega)$-measurable functions into a pseudometric space is simultaneously Euclidean-continuous
on a refined Ellentuck cube $\prod_{m < \omega} (s_{0,m}, B_m)^\omega$. -/
theorem exists_ellentuckCube_forall_continuousOn_of_r_measurable
    {Y : Type v} [PseudoMetricSpace Y]
    (f : ℕ → (CubeIdx ⊤ → InfSubNat) → Y) (hf : ∀ n : ℕ, IsStemMarczewskiRMeasurable (f n))
    (s₀ : CubeIdx ⊤ → Finset ℕ) (A₀ : CubeIdx ⊤ → InfSubNat)
    (hsA₀ : ∀ m, FinsetLtInfSub (s₀ m) (A₀ m)) :
    ∃ B : CubeIdx ⊤ → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      ∀ n : ℕ, ContinuousOn (f n) (Set.univ.pi fun m ↦ ellentuckSet (s₀ m) (B m)) := by
  obtain ⟨B, hBA₀, hcov⟩ := ellentuckCube_fusion s₀ A₀ hsA₀
    (Φ := fun n U ↦ ContinuousOn (f n) U) (fun _ _ _ hVU hU ↦ hU.mono hVU)
    fun n t C htC _ ↦ by
      obtain ⟨C', hC', hcont⟩ := exists_ellentuckCube_subset_continuousOn (hf n) t C htC
      exact ⟨C', hC', hcont⟩
  refine ⟨B, hBA₀, fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, hdisj, hBcov⟩ := hcov n
  exact continuousOn_of_finite_disjoint_isClosed_cover_continuousOn
    (fun i ↦ ⟨(hU i).2.2.1, (hU i).2.2.2⟩) hdisj hBcov

/-- Stemless whole-space specialization of
`exists_ellentuckCube_forall_continuousOn_of_r_measurable`. -/
theorem exists_ellentuckCube_forall_continuousOn_of_r_measurable_univ
    {Y : Type v} [PseudoMetricSpace Y]
    (f : ℕ → (CubeIdx ⊤ → InfSubNat) → Y) (hf : ∀ n : ℕ, IsStemMarczewskiRMeasurable (f n)) :
    ∃ B : CubeIdx ⊤ → InfSubNat,
      ∀ n : ℕ, ContinuousOn (f n) (Set.univ.pi fun m ↦ ellentuckSet ∅ (B m)) := by
  obtain ⟨B, -, hcont⟩ := exists_ellentuckCube_forall_continuousOn_of_r_measurable f hf
    (fun _ ↦ ∅) (fun _ ↦ InfSubNat.univ) (fun _ ↦ finsetLtInfSub_empty _)
  exact ⟨B, hcont⟩

private lemma perfect_ellentuckSet_empty (B : InfSubNat) :
    Perfect (ellentuckSet ∅ B) ∧ (ellentuckSet ∅ B).Nonempty := by
  refine ⟨⟨Descriptive.isClosed_ellentuckSet ∅ B, preperfect_iff_nhds.mpr ?_⟩,
    ellentuckSet_nonempty ∅ B⟩
  intro X hX U hU
  obtain ⟨m, -, hm_sub⟩ := IsOpen.exists_initialFinset_infSubCylinder_subset
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hU) 0
  let k : ℕ := X.enum m
  have hY_inf : ((X : Set ℕ) \ {k}).Infinite := X.infinite.sdiff (Set.finite_singleton k)
  let Y : InfSubNat := ⟨(X : Set ℕ) \ {k}, hY_inf⟩
  have hYB : Y ∈ ellentuckSet ∅ B := by
    rw [ellentuckSet_empty, mem_infSubCube_iff] at hX ⊢
    exact Set.sdiff_subset.trans hX
  have hYX : Y ≠ X := fun hEq ↦ by
    have hk_mem : k ∈ Y := hEq.symm ▸ X.enum_mem m
    exact hk_mem.2 rfl
  have hY_cyl : Y ∈ infSubCylinder (X.initialFinset m) := by
    rw [mem_infSubCylinder_iff, isNatInitialSegment_iff]
    right
    have hex_next : k < X.enum (m + 1) := X.strictMono_enum (Nat.lt_succ_self m)
    refine ⟨X.enum (m + 1), ⟨X.enum_mem (m + 1), hex_next.ne'⟩, ?_⟩
    ext n
    simp only [Finset.mem_coe, InfSubNat.mem_initialFinset, mem_ofPred_eq, Y]
    exact ⟨fun ⟨hnX, hnk⟩ ↦ ⟨⟨hnX, hnk.ne⟩, hnk.trans hex_next⟩,
      fun ⟨⟨hnX, hne⟩, hlt⟩ ↦ ⟨hnX, lt_of_le_of_ne (X.le_enum_of_lt_enum_succ hlt hnX) hne⟩⟩
  exact ⟨Y, ⟨interior_subset (hm_sub hY_cyl), hYB⟩, hYX⟩

/-- **Laver's theorem for stem-preserving $(r^\omega)$-measurable functions**: every sequence of
stem-preserving $(r^\omega)$-measurable maps $([\omega]^\omega)^\omega \to [0, 1]$ admits a
stemless Ellentuck cube $W = \prod_{m < \omega} (\emptyset, B_m)^\omega$ on which every $f_n$ is
Euclidean-continuous and compact nonempty perfect subsets $P_m \subseteq (\emptyset, B_m)^\omega$ on
whose product a subsequence converges monotonically and uniformly to a continuous limit. -/
theorem laver_r_measurable (f : ℕ → (CubeIdx ⊤ → InfSubNat) → unitInterval)
    (hf : ∀ n : ℕ, IsStemMarczewskiRMeasurable (f n)) (A₀ : CubeIdx ⊤ → InfSubNat) :
    ∃ (N : InfSubNat) (B : CubeIdx ⊤ → InfSubNat)
      (P : CubeIdx ⊤ → Set InfSubNat) (g : (CubeIdx ⊤ → InfSubNat) → unitInterval),
      (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      (∀ n : ℕ, ContinuousOn (f n) (Set.univ.pi fun m ↦ ellentuckSet ∅ (B m))) ∧
      (∀ m, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty ∧ P m ⊆ ellentuckSet ∅ (B m)) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  obtain ⟨B, hBA₀, hcont⟩ := exists_ellentuckCube_forall_continuousOn_of_r_measurable f hf
    (fun _ ↦ ∅) A₀ (fun _ ↦ finsetLtInfSub_empty _)
  obtain ⟨N, P, g, hP, hg, hunif, hmono⟩ :=
    laver_continuous_cubeIdx (fun m ↦ perfect_ellentuckSet_empty (B m)) f hcont
  exact ⟨N, B, P, g, hBA₀, hcont, hP, hg, hunif, hmono⟩

/-- **Counterexample to common Ellentuck continuity for literal $(r^d)$-measurable sequences
($2 \le d \le \omega$)**: using the closed $(r^d_0)$-sets $S_n$ from
`exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le`, the indicator sequence
$f_n = \mathbf{1}_{S_n} : ([\omega]^\omega)^d \to [0, 1]$ consists of stem-changing
$(r^d)$-measurable maps that cannot all be Euclidean-continuous on any Ellentuck $d$-cube. -/
theorem exists_isMarczewskiRMeasurable_seq_not_continuousOn_ellentuckCube
    {d : ℕ∞} (hd : (2 : ℕ∞) ≤ d) :
    ∃ f : ℕ → (CubeIdx d → InfSubNat) → unitInterval,
      (∀ n : ℕ, IsMarczewskiRMeasurable (f n)) ∧
      ∀ V ∈ ellentuckCubes d, ¬ ∀ n : ℕ, ContinuousOn (f n) V := by
  classical
  obtain ⟨S, hS, hdc, -, -⟩ := exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le hd
  let f : ℕ → (CubeIdx d → InfSubNat) → unitInterval := fun n x ↦ if x ∈ S n then 1 else 0
  have hf_meas : ∀ n : ℕ, IsMarczewskiRMeasurable (f n) := by
    intro n
    rw [isMarczewskiRMeasurable_iff]
    intro U _
    have hR : IsMarczewskiR (S n) := (hS n).2.isMarczewskiBurstin
    by_cases h1 : (1 : unitInterval) ∈ U <;> by_cases h0 : (0 : unitInterval) ∈ U
    · have hEq : f n ⁻¹' U = Set.univ := by
        ext x; by_cases hx : x ∈ S n <;> simp [f, hx, h1, h0]
      rw [hEq]; exact isMarczewskiBurstin_univ _
    · have hEq : f n ⁻¹' U = S n := by
        ext x; by_cases hx : x ∈ S n <;> simp [f, hx, h1, h0]
      rw [hEq]; exact hR
    · have hEq : f n ⁻¹' U = (S n)ᶜ := by
        ext x; by_cases hx : x ∈ S n <;> simp [f, hx, h1, h0]
      rw [hEq]; exact hR.compl
    · have hEq : f n ⁻¹' U = ∅ := by
        ext x; by_cases hx : x ∈ S n <;> simp [f, hx, h1, h0]
      rw [hEq]; exact isMarczewskiBurstin_empty _
  refine ⟨f, hf_meas, fun V hV hcont ↦ ?_⟩
  obtain ⟨x₀, hx₀V, hx₀U⟩ := (hdc V hV).1
  obtain ⟨n, hx₀S⟩ := mem_iUnion.mp hx₀U
  let Uhalf : Set unitInterval := {y : unitInterval | (1 / 2 : ℝ) < (y : ℝ)}
  have hUhalf_open : IsOpen Uhalf :=
    isOpen_Ioi.preimage continuous_subtype_val
  have hpre_eq : f n ⁻¹' Uhalf = S n := by
    ext x
    by_cases hx : x ∈ S n <;> simp [f, Uhalf, hx]
    norm_num
  obtain ⟨O, hO_open, hVO_eq⟩ := continuousOn_iff'.mp (hcont n) Uhalf hUhalf_open
  rw [hpre_eq] at hVO_eq
  have hx₀O : x₀ ∈ O := by
    have hmem : x₀ ∈ S n ∩ V := ⟨hx₀S, hx₀V⟩
    rw [hVO_eq] at hmem
    exact hmem.1
  have hO_nhds : O ∈ 𝓝 x₀ := hO_open.mem_nhds hx₀O
  rw [nhds_pi, Filter.mem_pi'] at hO_nhds
  obtain ⟨I, t, ht, htO⟩ := hO_nhds
  rcases isEllentuckCube_iff.mp (mem_ellentuckCubes_iff.mp hV) with ⟨s, B, hsB, rfl⟩
  choose k hk_card hk_cyl using fun m : I ↦
    IsOpen.exists_initialFinset_infSubCylinder_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (ht m.1)) (s m.1).card
  let u : CubeIdx d → Finset ℕ := fun m ↦
    if hm : m ∈ I then (x₀ m).initialFinset (k ⟨m, hm⟩) else s m
  let C : CubeIdx d → InfSubNat := fun m ↦
    if hm : m ∈ I then (B m).dropFinset (u m) else B m
  have huC : ∀ m, FinsetLtInfSub (u m) (C m) := fun m ↦ by
    dsimp only [u, C]; split_ifs with hm
    · exact InfSubNat.finsetLtInfSub_dropFinset (B m) _
    · exact hsB m
  let W : Set (CubeIdx d → InfSubNat) := Set.univ.pi fun m ↦ ellentuckSet (u m) (C m)
  have hW_mem : W ∈ ellentuckCubes d :=
    mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr ⟨u, C, huC, rfl⟩)
  have hWV : W ⊆ Set.univ.pi fun m ↦ ellentuckSet (s m) (B m) := fun y hy m _ ↦ by
    have hym := hy m (mem_univ m)
    dsimp only [u, C] at hym
    split_ifs at hym with hm
    · exact Descriptive.ellentuckSet_initialFinset_dropFinset_subset
        (hx₀V m (mem_univ m)) (hk_card ⟨m, hm⟩) hym
    · exact hym
  have hWO : W ⊆ O := fun y hy ↦ htO fun m hmI ↦ by
    have hym := hy m (mem_univ m)
    dsimp only [u, C] at hym
    have hm' : m ∈ I := hmI
    simp only [hm', ↓reduceDIte] at hym
    exact interior_subset (hk_cyl ⟨m, hm'⟩ (ellentuckSet_subset_infSubCylinder _ _ hym))
  have hWS : W ⊆ S n := fun y hy ↦ by
    have hmem : y ∈ O ∩ Set.univ.pi fun m ↦ ellentuckSet (s m) (B m) := ⟨hWO hy, hWV hy⟩
    rw [← hVO_eq] at hmem
    exact hmem.1
  obtain ⟨R, hR, hRW, hRdisj⟩ := (isMarczewskiRNull_iff_disjoint.mp (hS n).2) W hW_mem
  obtain ⟨y, hyR⟩ := (mem_ellentuckCubes_iff.mp hR).nonempty
  exact Set.disjoint_left.mp hRdisj hyR (hWS (hRW hyR))

end SequenceContinuityAndLaver

section CantorSubspaceCompletelyRamsey

private noncomputable def cantorInfSubEmb (B : InfSubNat) (z : ℕ → Bool) : InfSubNat :=
  InfSubNat.ofStrictMono (fun k ↦ B.enum (2 * k + if z k then 1 else 0)) fun k₁ k₂ hlt ↦
    B.strictMono_enum (by split_ifs <;> omega)

private lemma cantorInfSubEmb_mem_infSubCube (B : InfSubNat) (z : ℕ → Bool) :
    cantorInfSubEmb B z ∈ infSubCube B := by
  rw [mem_infSubCube_iff]
  rintro _ ⟨k, rfl⟩
  exact B.enum_mem _

private lemma cantorInfSubEmb_enum (B : InfSubNat) (z : ℕ → Bool) (k : ℕ) :
    (cantorInfSubEmb B z).enum k = B.enum (2 * k + if z k then 1 else 0) :=
  congrFun (InfSubNat.enum_ofStrictMono _ _) k

private lemma cantorInfSubEmb_injective (B : InfSubNat) : Injective (cantorInfSubEmb B) := by
  intro z₁ z₂ hEq
  funext k
  have h1 : (cantorInfSubEmb B z₁).enum k = (cantorInfSubEmb B z₂).enum k :=
    congrArg (fun X : InfSubNat ↦ X.enum k) hEq
  rw [cantorInfSubEmb_enum, cantorInfSubEmb_enum] at h1
  have hidx := B.enum_injective h1
  by_cases b1 : z₁ k <;> by_cases b2 : z₂ k <;> simp [b1, b2] at hidx ⊢

private lemma continuous_cantorInfSubEmb (B : InfSubNat) : Continuous (cantorInfSubEmb B) := by
  rw [InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro n
  refine continuous_discrete_rng.mpr fun b ↦ isOpen_iff_mem_nhds.mpr fun z hzb ↦ ?_
  have heq : ∀ z' : ℕ → Bool, (∀ k < n + 1, z' k = z k) →
      (cantorInfSubEmb B z').toCantor n = (cantorInfSubEmb B z).toCantor n := by
    intro z' hz'
    have hmem : n ∈ cantorInfSubEmb B z' ↔ n ∈ cantorInfSubEmb B z := by
      simp only [InfSubNat.mem_iff_exists_enum_eq, cantorInfSubEmb_enum]
      refine ⟨?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · have hle : k ≤ n := by
          have hk_le := B.le_enum (2 * k + if z' k then 1 else 0)
          rw [hk] at hk_le; omega
        have hzeq : z' k = z k := hz' k (Nat.lt_succ_of_le hle)
        rw [← hzeq]; exact hk
      · have hle : k ≤ n := by
          have hk_le := B.le_enum (2 * k + if z k then 1 else 0)
          rw [hk] at hk_le; omega
        have hzeq : z' k = z k := hz' k (Nat.lt_succ_of_le hle)
        rw [hzeq]; exact hk
    by_cases hn : n ∈ cantorInfSubEmb B z
    · simp [(InfSubNat.toCantor_eq_true_iff _ _).mpr (hmem.mpr hn),
        (InfSubNat.toCantor_eq_true_iff _ _).mpr hn]
    · simp [(InfSubNat.toCantor_eq_false_iff _ _).mpr (mt hmem.mp hn),
        (InfSubNat.toCantor_eq_false_iff _ _).mpr hn]
  have hNhd : {z' : ℕ → Bool | ∀ k ∈ Finset.range (n + 1), z' k = z k} ∈ 𝓝 z := by
    have hEq : {z' : ℕ → Bool | ∀ k ∈ Finset.range (n + 1), z' k = z k} =
        ⋂ k ∈ Finset.range (n + 1), (fun p : ℕ → Bool ↦ p k) ⁻¹' {z k} := by
      ext z'
      simp
    rw [hEq]
    exact (isOpen_biInter_finset fun k _ ↦
      (isOpen_discrete ({z k} : Set Bool)).preimage (continuous_apply k)).mem_nhds
      (by simp)
  refine Filter.mem_of_superset hNhd fun z' hz' ↦ ?_
  simpa [Set.mem_preimage, Set.mem_singleton_iff,
    heq z' fun k hk ↦ hz' k (Finset.mem_range.mpr hk)] using hzb

/-- **Simultaneous Cantor-subspace reduction for completely Ramsey sequences**: every countable
sequence of completely Ramsey measurable functions $f_n : [\omega]^\omega \to Y$ into a
pseudometric space becomes simultaneously Euclidean-continuous on a closed Cantor subspace
$P \subseteq [\omega]^\omega$ homeomorphic to $2^\omega$. -/
theorem exists_homeomorph_cantor_forall_continuousOn_of_completelyRamsey
    {Y : Type*} [PseudoMetricSpace Y]
    (f : ℕ → InfSubNat → Y) (hf : ∀ n : ℕ, ∀ U : Set Y, IsOpen U → IsCompletelyRamsey (f n ⁻¹' U)) :
    ∃ P : Set InfSubNat, Nonempty (P ≃ₜ (ℕ → Bool)) ∧ ∀ n : ℕ, ContinuousOn (f n) P := by
  let e1 : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
  let f1 : ℕ → (CubeIdx 1 → InfSubNat) → Y := fun n x ↦ f n (e1 x)
  have hf1_meas : ∀ n : ℕ, IsStemMarczewskiRMeasurable (f1 n) := fun n ↦
    (isStemMarczewskiRMeasurable_iff_of_le_one (d := 1) le_rfl).mpr
      (isMarczewskiRMeasurable_iff.mpr fun U hU ↦ isMarczewskiR_one_iff.mpr (hf n U hU))
  obtain ⟨B', -, hcov⟩ := ellentuckCube_fusion (fun _ : CubeIdx 1 ↦ (∅ : Finset ℕ))
    (fun _ ↦ InfSubNat.univ) (fun _ ↦ finsetLtInfSub_empty _)
    (Φ := fun n U ↦ ContinuousOn (f1 n) U) (fun _ _ _ hVU hU ↦ hU.mono hVU)
    fun n t C htC _ ↦ exists_ellentuckCube_subset_continuousOn (hf1_meas n) t C htC
  have hf1_cont : ∀ n : ℕ, ContinuousOn (f1 n) (Set.univ.pi fun m ↦ ellentuckSet ∅ (B' m)) := by
    intro n
    obtain ⟨ι, _, U, hU, hdisj, hBcov⟩ := hcov n
    exact continuousOn_of_finite_disjoint_isClosed_cover_continuousOn
      (fun i ↦ ⟨(hU i).2.2.1, (hU i).2.2.2⟩) hdisj hBcov
  let i0 : CubeIdx 1 := default
  let B : InfSubNat := B' i0
  have hf_contB : ∀ n : ℕ, ContinuousOn (f n) (infSubCube B) := fun n ↦ by
    have hmaps : MapsTo e1.symm (infSubCube B) (Set.univ.pi fun m ↦ ellentuckSet ∅ (B' m)) :=
      fun X hX m _ ↦ by
        have hm : m = i0 := Subsingleton.elim m i0
        simpa [hm, ellentuckSet_empty, e1, B] using hX
    simpa [f1, Function.comp_def] using (hf1_cont n).comp e1.symm.continuous.continuousOn hmaps
  let emb := cantorInfSubEmb B
  have hemb_closed : IsClosedEmbedding emb :=
    (continuous_cantorInfSubEmb B).isClosedEmbedding (cantorInfSubEmb_injective B)
  let P : Set InfSubNat := Set.range emb
  have hP_sub : P ⊆ infSubCube B := by
    rintro _ ⟨z, rfl⟩
    exact cantorInfSubEmb_mem_infSubCube B z
  exact ⟨P, ⟨hemb_closed.isEmbedding.toHomeomorph.symm⟩, fun n ↦ (hf_contB n).mono hP_sub⟩

/-- **Laver's theorem for completely Ramsey measurable functions**: every sequence of completely
Ramsey measurable maps $f_n : [\omega]^\omega \to [0, 1]$ restricts simultaneously to continuous
maps on a Cantor subspace $P \subseteq [\omega]^\omega$ ($P \simeq_{\mathrm{top}} 2^\omega$), and
admits an infinite index subset $N \in [\omega]^\omega$ on which $(f_{N(k)})$ converges
monotonically and uniformly on a nonempty perfect subset $Q \subseteq P$. -/
theorem laver_completelyRamsey (f : ℕ → InfSubNat → unitInterval)
    (hf : ∀ n : ℕ, ∀ U : Set unitInterval, IsOpen U → IsCompletelyRamsey (f n ⁻¹' U)) :
    ∃ (P : Set InfSubNat) (_ : (ℕ → Bool) ≃ₜ P)
      (N : InfSubNat) (Q : Set InfSubNat) (g : InfSubNat → unitInterval),
      Q ⊆ P ∧ IsCompact Q ∧ Perfect Q ∧ Q.Nonempty ∧
      (∀ n : ℕ, ContinuousOn (f n) P) ∧ ContinuousOn g Q ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ)) (fun x ↦ (g x : ℝ)) atTop Q ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Q, f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Q, f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  obtain ⟨P, ⟨hhome⟩, hcont⟩ :=
    exists_homeomorph_cantor_forall_continuousOn_of_completelyRamsey f hf
  let e : (ℕ → Bool) ≃ₜ P := hhome.symm
  let i0 : CubeIdx ⊤ := ⟨0, WithTop.coe_lt_top 0⟩
  let f₀ : ℕ → (CubeIdx ⊤ → InfSubNat) → unitInterval := fun n x ↦ f n (x i0)
  have hP_compact : IsCompact P := by
    have : CompactSpace (P : Type) := e.compactSpace
    exact isCompact_iff_isCompact_univ.mpr isCompact_univ
  have hP_closed : IsClosed P := hP_compact.isClosed
  have hCantor_perf : Perfect (Set.univ : Set (ℕ → Bool)) :=
    (TauCeti.perfectSpace_pi (π := fun _ : ℕ ↦ Bool)).univ_perfect
  have hP_perf : Perfect P ∧ P.Nonempty := by
    refine ⟨⟨hP_closed, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩,
      ⟨e (fun _ ↦ false), (e _).2⟩⟩
    have hU' : (e ⁻¹' ((Subtype.val : P → InfSubNat) ⁻¹' U)) ∈ 𝓝 (e.symm ⟨x, hx⟩) := by
      have hcont_at : ContinuousAt (Subtype.val ∘ e) (e.symm ⟨x, hx⟩) :=
        continuousAt_subtype_val.comp e.continuous.continuousAt
      have hU_eq : (Subtype.val ∘ e) (e.symm ⟨x, hx⟩) = x := by simp
      rw [ContinuousAt, hU_eq] at hcont_at
      exact hcont_at hU
    obtain ⟨w, hwU, hwne⟩ :=
      (preperfect_iff_nhds.mp hCantor_perf.2) (e.symm ⟨x, hx⟩) trivial _ hU'
    refine ⟨(e w).1, ⟨hwU.1, (e w).2⟩, fun hEq ↦ hwne ?_⟩
    have hsub : e w = ⟨x, hx⟩ := Subtype.ext hEq
    simpa using congrArg e.symm hsub
  let Q₀ : CubeIdx ⊤ → Set InfSubNat := fun _ ↦ P
  have hf₀_cont : ∀ n : ℕ, ContinuousOn (f₀ n) (Set.univ.pi Q₀) := fun n ↦
    (hcont n).comp (continuous_apply i0).continuousOn fun x hx ↦ hx i0 (mem_univ _)
  obtain ⟨N, P', g₀, hP', hg₀, hunif₀, hmono₀⟩ :=
    laver_continuous_cubeIdx (fun _ ↦ hP_perf) f₀ hf₀_cont
  let Q : Set InfSubNat := P' i0
  have hQ_sub : Q ⊆ P := (hP' i0).2.2.2
  have hex_mem : ∀ m : CubeIdx ⊤, (P' m).Nonempty := fun m ↦ (hP' m).2.2.1
  choose p₀ hp₀ using hex_mem
  let liftPt : InfSubNat → (CubeIdx ⊤ → InfSubNat) := fun x ↦ Function.update p₀ i0 x
  have hlift_cont : Continuous liftPt := continuous_pi fun m ↦ by
    rcases eq_or_ne m i0 with rfl | hne
    · exact continuous_id.congr fun x ↦ (Function.update_self i0 x p₀).symm
    · exact continuous_const.congr fun x ↦ (Function.update_of_ne hne x p₀).symm
  have hlift_maps : MapsTo liftPt Q (Set.univ.pi P') := fun x hx m _ ↦ by
    rcases eq_or_ne m i0 with rfl | hne
    · simpa [liftPt] using hx
    · simpa [liftPt, hne] using hp₀ m
  let g : InfSubNat → unitInterval := fun x ↦ g₀ (liftPt x)
  have hunif : TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
      (fun x ↦ (g x : ℝ)) atTop Q := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif₀ ⊢
    intro ε hε
    filter_upwards [hunif₀ ε hε] with k hk x hx
    simpa [f₀, g, liftPt] using hk (liftPt x) (hlift_maps hx)
  refine ⟨P, e, N, Q, g, hQ_sub, (hP' i0).1, (hP' i0).2.1, (hP' i0).2.2.1, hcont,
    hg₀.comp hlift_cont.continuousOn hlift_maps, hunif, ?_⟩
  rcases hmono₀ with hmono | hanti
  · exact Or.inl fun k₁ k₂ hk x hx ↦ by
      simpa [f₀, liftPt] using hmono hk (liftPt x) (hlift_maps hx)
  · exact Or.inr fun k₁ k₂ hk x hx ↦ by
      simpa [f₀, liftPt] using hanti hk (liftPt x) (hlift_maps hx)

end CantorSubspaceCompletelyRamsey

section JointNonVacuityWitnesses

private lemma isMarczewskiS_of_continuous_coord {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, RegularSpace (X m)] {Y : Type*} [TopologicalSpace Y]
    (i0 : CubeIdx d) {g : X i0 → Y} (hg : Continuous g) :
    IsMarczewskiSMeasurable (fun x : ∀ m, X m ↦ g (x i0)) := by
  classical
  rw [isMarczewskiSMeasurable_iff]
  intro U hU
  rw [isMarczewskiS_iff_subset_or_disjoint]
  intro P hP
  obtain ⟨F, hF, rfl⟩ := isPerfectCube_iff.mp (mem_perfectCubes_iff.mp hP)
  by_cases hInt : (F i0 ∩ g ⁻¹' U).Nonempty
  · obtain ⟨y₀, hy₀F, hy₀U⟩ := hInt
    have hV_open : IsOpen (g ⁻¹' U) := hU.preimage hg
    have hU_nhds : g ⁻¹' U ∈ 𝓝 y₀ := hV_open.mem_nhds hy₀U
    obtain ⟨V, hV_op, hy₀V, hclV⟩ := (isCompact_singleton (x := y₀)).exists_isOpen_closure_subset
      (by simpa using hU_nhds)
    let K₀ : Set (X i0) := closure (V ∩ F i0)
    obtain ⟨hK₀_perf, hK₀_ne⟩ :=
      (hF i0).1.closure_nhds_inter y₀ hy₀F (hy₀V (mem_singleton y₀)) hV_op
    have hK₀F : K₀ ⊆ F i0 :=
      (closure_mono inter_subset_right).trans (hF i0).1.closed.closure_eq.subset
    have hK₀U : K₀ ⊆ g ⁻¹' U := (closure_mono inter_subset_left).trans hclV
    let G : ∀ m : CubeIdx d, Set (X m) := Function.update F i0 K₀
    refine ⟨Set.univ.pi G, mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨G, fun m ↦ ?_, rfl⟩),
      fun x hx m _ ↦ ?_, Or.inl fun x hx ↦ hK₀U ?_⟩
    · rcases eq_or_ne m i0 with rfl | hne
      · simpa [G] using ⟨hK₀_perf, hK₀_ne⟩
      · simpa [G, hne] using hF m
    · rcases eq_or_ne m i0 with rfl | hne
      · exact hK₀F (by simpa [G] using hx m (mem_univ m))
      · simpa [G, hne] using hx m (mem_univ m)
    · simpa [G] using hx i0 (mem_univ i0)
  · refine ⟨Set.univ.pi F, mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨F, hF, rfl⟩),
      Subset.rfl, Or.inr (Set.disjoint_left.mpr fun x hx hfx ↦ ?_)⟩
    exact hInt ⟨x i0, hx i0 (mem_univ i0), hfx⟩

private lemma isMarczewskiV_of_continuous_coord {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (i0 : CubeIdx d) {g : (ℕ → Bool) → Y} (hg : Continuous g) :
    IsMarczewskiVMeasurable (fun x : CubeIdx d → (ℕ → Bool) ↦ g (x i0)) := by
  classical
  rw [isMarczewskiVMeasurable_iff]
  intro U hU
  rw [isMarczewskiV_iff_subset_or_disjoint]
  intro P hP
  obtain ⟨D, h, hD, rfl⟩ := isSilverCube_iff.mp (mem_silverCubes_iff.mp hP)
  by_cases hInt : (silverCylinder (D i0) (h i0) ∩ g ⁻¹' U).Nonempty
  · obtain ⟨y₀, hy₀C, hy₀U⟩ := hInt
    have hnhds : g ⁻¹' U ∈ 𝓝 y₀ := (hU.preimage hg).mem_nhds hy₀U
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, htU⟩ := hnhds
    let D' : CubeIdx d → Set ℕ := fun m ↦ if m = i0 then D i0 ∪ ↑I else D m
    let h' : CubeIdx d → ℕ → Bool := fun m k ↦ if m = i0 ∧ k ∈ I then y₀ k else h m k
    have hD' : ∀ m, (D' m)ᶜ.Infinite := fun m ↦ by
      dsimp only [D']; split_ifs with hm
      · rw [compl_union]; exact (hD i0).sdiff I.finite_toSet
      · exact hD m
    have hsub : Set.univ.pi (fun m ↦ silverCylinder (D' m) (h' m)) ⊆
        Set.univ.pi (fun m ↦ silverCylinder (D m) (h m)) := fun x hx m _ ↦ by
      have hxm := hx m (mem_univ m)
      dsimp only [D', h'] at hxm
      split_ifs at hxm with hm
      · subst hm
        refine (silverCylinder_subset_iff.mpr ⟨subset_union_left, fun k hkD ↦ ?_⟩) hxm
        by_cases hkI : k ∈ I <;> simp [hkI, mem_silverCylinder_iff.mp hy₀C k hkD]
      · exact (silverCylinder_subset_iff.mpr ⟨Subset.rfl, fun k _ ↦ by simp [hm]⟩) hxm
    refine ⟨Set.univ.pi fun m ↦ silverCylinder (D' m) (h' m),
      mem_silverCubes_iff.mpr (isSilverCube_iff.mpr ⟨D', h', hD', rfl⟩), hsub, Or.inl fun x hx ↦ ?_⟩
    apply htU
    intro k hkI
    have hx0 := hx i0 (mem_univ i0)
    dsimp only [D', h'] at hx0
    simp only [↓reduceIte, mem_silverCylinder_iff] at hx0
    have hxk : x i0 k = y₀ k := by
      have hkI' : k ∈ I := Finset.mem_coe.mp hkI
      have hEq := hx0 k (Or.inr hkI)
      simpa [hkI'] using hEq
    rw [hxk]
    exact mem_of_mem_nhds (ht k)
  · refine ⟨Set.univ.pi fun m ↦ silverCylinder (D m) (h m),
      mem_silverCubes_iff.mpr (isSilverCube_iff.mpr ⟨D, h, hD, rfl⟩), Subset.rfl,
      Or.inr (Set.disjoint_left.mpr fun x hx hfx ↦ hInt ⟨x i0, hx i0 (mem_univ i0), hfx⟩)⟩

/-- Non-degenerate intended-domain witness verifying joint satisfiability of the hypotheses of
`laver_s_measurable` on `ℝ^{CubeIdx ⊤}` with `Q_m = [0, 1]`. -/
theorem witness_laver_s_measurable_real :
    ∃ (f : ℕ → (CubeIdx ⊤ → ℝ) → unitInterval) (Q : CubeIdx ⊤ → Set ℝ),
      (∀ n : ℕ, IsMarczewskiSMeasurable (f n)) ∧ (∀ m, Perfect (Q m) ∧ (Q m).Nonempty) := by
  let i0 : CubeIdx ⊤ := ⟨0, WithTop.coe_lt_top 0⟩
  let g : ℕ → ℝ → unitInterval := fun n y ↦
    ⟨min (max (y / ((n : ℝ) + 1)) 0) 1,
      le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    (((continuous_id.div_const ((n : ℝ) + 1)).max continuous_const).min
      continuous_const).subtype_mk _
  refine ⟨fun n x ↦ g n (x i0), fun _ ↦ Set.Icc (0 : ℝ) 1,
    fun n ↦ isMarczewskiS_of_continuous_coord i0 (hg_cont n),
    fun _ ↦ ⟨⟨isClosed_Icc, ?_⟩, ⟨0, by norm_num⟩⟩⟩
  rw [← closure_interior_Icc (zero_ne_one : (0 : ℝ) ≠ 1)]
  exact (isOpen_interior.preperfect).perfect_closure.acc

/-- Non-degenerate intended-domain witness verifying joint satisfiability of the hypotheses of
`laver_v_measurable` on `(2^ω)^{CubeIdx ⊤}` with `P₀ = univ`. -/
theorem witness_laver_v_measurable_cantor :
    ∃ (f : ℕ → (CubeIdx ⊤ → (ℕ → Bool)) → unitInterval)
      (P₀ : Set (CubeIdx ⊤ → (ℕ → Bool))),
      (∀ n : ℕ, IsMarczewskiVMeasurable (f n)) ∧ P₀ ∈ silverCubes ⊤ := by
  let i0 : CubeIdx ⊤ := ⟨0, WithTop.coe_lt_top 0⟩
  let g : ℕ → (ℕ → Bool) → unitInterval := fun n z ↦ if z n then 1 else 0
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    (continuous_of_discreteTopology (α := Bool)
      (f := fun b : Bool ↦ if b then (1 : unitInterval) else 0)).comp (continuous_apply n)
  refine ⟨fun n x ↦ g n (x i0), Set.univ,
    fun n ↦ isMarczewskiV_of_continuous_coord i0 (hg_cont n),
    mem_silverCubes_iff.mpr (isSilverCube_univ ⊤)⟩

/-- Non-degenerate intended-domain witness verifying joint satisfiability of the hypotheses of
`laver_r_measurable` on `([ω]^ω)^{CubeIdx ⊤}` with `A₀ = univ` and of `laver_completelyRamsey`. -/
theorem witness_laver_r_and_completelyRamsey :
    ∃ (f : ℕ → (CubeIdx ⊤ → InfSubNat) → unitInterval)
      (h : ℕ → InfSubNat → unitInterval) (A₀ : CubeIdx ⊤ → InfSubNat),
      (∀ m, A₀ m = InfSubNat.univ) ∧
      (∀ n : ℕ, IsStemMarczewskiRMeasurable (f n)) ∧
      (∀ n : ℕ, ∀ U : Set unitInterval, IsOpen U → IsCompletelyRamsey (h n ⁻¹' U)) := by
  classical
  let i0 : CubeIdx ⊤ := ⟨0, WithTop.coe_lt_top 0⟩
  let φ : Bool → unitInterval := fun b ↦ if b then 1 else 0
  let h : ℕ → InfSubNat → unitInterval := fun n X ↦ φ (X.toCantor n)
  have hh_cont : ∀ n : ℕ, Continuous (h n) := fun n ↦
    (continuous_of_discreteTopology (α := Bool) (f := φ)).comp
      (InfSubNat.continuous_toCantor_apply n)
  let f : ℕ → (CubeIdx ⊤ → InfSubNat) → unitInterval := fun n x ↦ h n (x i0)
  have hf_meas : ∀ n : ℕ, IsStemMarczewskiRMeasurable (f n) := fun n ↦ by
    rw [isStemMarczewskiRMeasurable_iff]
    intro U _
    rw [isStemMarczewskiR_iff]
    intro s A _
    by_cases hns : n ∈ s i0
    · have h1_val : ∀ x ∈ Set.univ.pi fun m ↦ ellentuckSet (s m) (A m), f n x = 1 :=
        fun x hx ↦ by
          have hmem : n ∈ x i0 := (mem_ellentuckSet_iff.mp (hx i0 (mem_univ i0))).1.subset hns
          have htrue : (x i0).toCantor n = true :=
            (InfSubNat.toCantor_eq_true_iff (x i0) n).mpr hmem
          simp only [f, h, htrue, φ, ↓reduceIte]
      by_cases h1 : (1 : unitInterval) ∈ U
      · exact ⟨A, fun _ ↦ Subset.rfl, Or.inl fun x hx ↦ by simpa [h1_val x hx] using h1⟩
      · exact ⟨A, fun _ ↦ Subset.rfl,
          Or.inr (Set.disjoint_left.mpr fun x hx hfx ↦ h1 (by simpa [h1_val x hx] using hfx))⟩
    · let B : CubeIdx ⊤ → InfSubNat := Function.update A i0 ((A i0).dropUpTo n)
      have hBA : ∀ m, (B m : Set ℕ) ⊆ A m := fun m ↦ by
        rcases eq_or_ne m i0 with rfl | hne
        · simpa [B] using (A i0).dropUpTo_subset n
        · simp [B, hne]
      have hnot : ∀ x ∈ Set.univ.pi (fun m ↦ ellentuckSet (s m) (B m)), n ∉ x i0 := by
        intro x hx hmem
        have hxm := mem_ellentuckSet_iff.mp (hx i0 (mem_univ i0))
        simp only [B, Function.update_self] at hxm
        exact (Nat.lt_irrefl n) (InfSubNat.mem_dropUpTo_iff.mp (hxm.2 ⟨hmem, hns⟩)).2
      have h0_val : ∀ x ∈ Set.univ.pi (fun m ↦ ellentuckSet (s m) (B m)), f n x = 0 :=
        fun x hx ↦ by
          have hfalse : (x i0).toCantor n = false :=
            (InfSubNat.toCantor_eq_false_iff (x i0) n).mpr (hnot x hx)
          simp only [f, h, hfalse, φ, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (0 : unitInterval) ∈ U
      · exact ⟨B, hBA, Or.inl fun x hx ↦ by simpa [h0_val x hx] using h0⟩
      · exact ⟨B, hBA,
          Or.inr (Set.disjoint_left.mpr fun x hx hfx ↦ h0 (by simpa [h0_val x hx] using hfx))⟩
  exact ⟨f, h, fun _ ↦ InfSubNat.univ, fun _ ↦ rfl, hf_meas,
    fun n U hU ↦ (hU.preimage (hh_cont n)).isCompletelyRamsey⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2506_06458
