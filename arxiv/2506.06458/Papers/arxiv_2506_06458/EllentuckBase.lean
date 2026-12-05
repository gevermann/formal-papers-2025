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

public import PaperLib.SetTheory.Descriptive.GalvinPrikry
public import PaperLib.Topology.Metrizable.Bing
public import Papers.arxiv_2506_06458.BurstinBase

/-!
# Ellentuck Cubes, $(r^d)$-Measurability, and $\sigma$-Discrete Open Covers

This module develops Ellentuck $d$-cubes and the $(r^d)$ / $(r^d_0)$ Marczewski–Burstin bases
from Section 2 of Hołubowski and Kusiński (`arXiv:2506.06458v2`), together with the
$\sigma$-discrete small-diameter open cover refinement used in Section 3:

1. **Ellentuck basic sets and cubes** (`mem_ellentuckSet_iff_max_lt_min`,
   `iUnion_powerset_ellentuckSet`, `IsEllentuckCube`, `ellentuckCubes`, `IsMarczewskiR`,
   `IsMarczewskiRNull`, `IsMarczewskiRMeasurable`).
2. **One-dimensional equivalences** (`isMarczewskiR_one_iff`, `isMarczewskiRNull_one_iff`):
   identifying $(r^1)$ with completely Ramsey sets (`Descriptive.IsCompletelyRamsey`) and
   $(r^1_0)$ with Ramsey-null sets (`Descriptive.IsRamseyNull`).
3. **$\sigma$-discrete small-diameter open covers**
   (`exists_sigmaDiscrete_open_cover_ediam_le`) for arbitrary pseudometric spaces.
4. **Literal $(r^d)$ inclusion counterexample** (`LiteralIsMarczewskiR`,
   `not_literalIsMarczewskiR_zero_mem`): witness showing the reversed inclusion in the source's
   definition of $(r^d)$ fails on the clopen set $\{X \in [\omega]^\omega \mid 0 \in X\}$.

## Main declarations

- `Papers.arxiv_2506_06458.mem_ellentuckSet_iff_max_lt_min`,
  `Papers.arxiv_2506_06458.iUnion_powerset_ellentuckSet`
- `Papers.arxiv_2506_06458.IsEllentuckCube`,
  `Papers.arxiv_2506_06458.ellentuckCubes`,
  `Papers.arxiv_2506_06458.IsMarczewskiR`,
  `Papers.arxiv_2506_06458.IsMarczewskiRNull`,
  `Papers.arxiv_2506_06458.IsMarczewskiRMeasurable`
- `Papers.arxiv_2506_06458.isMarczewskiR_one_iff`,
  `Papers.arxiv_2506_06458.isMarczewskiRNull_one_iff`
- `Papers.arxiv_2506_06458.exists_sigmaDiscrete_open_cover_ediam_le`
- `Papers.arxiv_2506_06458.LiteralIsMarczewskiR`,
  `Papers.arxiv_2506_06458.not_literalIsMarczewskiR_zero_mem`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 1 (L100–110): `mem_ellentuckSet_iff_max_lt_min`, `isMarczewskiR_one_iff`,
  `isMarczewskiRNull_one_iff`.
- Section 2 (L340–362, powerset union identity for Ellentuck basic sets):
  `IsEllentuckCube`, `ellentuckCubes`, `IsMarczewskiR`, `IsMarczewskiRNull`,
  `iUnion_powerset_ellentuckSet`.
- Section 3 (L483–485, L536–538, L656–658): `exists_sigmaDiscrete_open_cover_ediam_le`.

## Formalization Notes

- Section 2 (L342–345): the definition of $(r^d)$ prints $S \subseteq V$ or
  $S \subseteq ([\omega]^\omega)^d \setminus V$ in place of $V \subseteq S$ or
  $V \subseteq ([\omega]^\omega)^d \setminus S$; formalized via `IsMarczewskiBurstin` with a
  counterexample to the literal formulation in `not_literalIsMarczewskiR_zero_mem`.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Topology Descriptive
open scoped ENNReal Papers.arxiv_2506_06458

section EllentuckCubes

/-- Equivalence between `X ∈ ellentuckSet s A` and the paper's characterization
$s \subseteq X \subseteq A \cup s \land \forall a \in s,\; \forall b \in X \setminus s,\; a < b$
whenever $s < A$ (`FinsetLtInfSub s A`). -/
theorem mem_ellentuckSet_iff_max_lt_min {s : Finset ℕ} {A X : InfSubNat}
    (hsA : FinsetLtInfSub s A) :
    X ∈ ellentuckSet s A ↔
      (s : Set ℕ) ⊆ ↑X ∧ (↑X : Set ℕ) ⊆ ↑A ∪ ↑s ∧
        ∀ a ∈ s, ∀ b ∈ (↑X : Set ℕ) \ ↑s, a < b := by
  refine ⟨fun hX ↦ ?_, fun ⟨hsX, hXAs, hlt⟩ ↦ ?_⟩
  · refine ⟨hX.1.subset, fun n hn ↦ (em (n ∈ (s : Set ℕ))).elim Or.inr fun hns ↦
      Or.inl (hX.2 ⟨hn, hns⟩), fun a ha b ⟨hbX, hbs⟩ ↦ hsA a ha b (hX.2 ⟨hbX, hbs⟩)⟩
  · have hdiff_inf : ((↑X : Set ℕ) \ ↑s).Infinite := X.infinite.sdiff s.finite_toSet
    let k : ℕ := Nat.nth (· ∈ (↑X : Set ℕ) \ ↑s) 0
    have hk_mem : k ∈ (↑X : Set ℕ) \ ↑s := Nat.nth_mem_of_infinite hdiff_inf 0
    have hk_le : ∀ b ∈ (↑X : Set ℕ) \ ↑s, k ≤ b := fun b hb ↦ by
      classical
      rw [← Nat.nth_count (p := (· ∈ (↑X : Set ℕ) \ ↑s)) hb]
      exact (Nat.nth_strictMono hdiff_inf).monotone (Nat.zero_le _)
    refine ⟨Or.inr ⟨k, hk_mem.1, ?_⟩, fun b hb ↦ (hXAs hb.1).resolve_right hb.2⟩
    ext n
    refine ⟨fun hn ↦ ⟨hsX hn, hlt n hn k hk_mem⟩, fun ⟨hnX, hnk⟩ ↦ by_contra fun hns ↦ ?_⟩
    exact (hk_le n ⟨hnX, hns⟩).not_gt hnk

/-- **Powerset union identity for Ellentuck basic sets**: for any finite $s \subseteq \mathbb{N}$
and infinite $A \subseteq \mathbb{N}$ with $s < A$,
$\bigcup_{\alpha \in \mathcal{P}(s)} (\alpha, A)^\omega = (\emptyset, s \cup A)^\omega$. -/
theorem iUnion_powerset_ellentuckSet {s : Finset ℕ} {A : InfSubNat} (hsA : FinsetLtInfSub s A) :
    (⋃ α ∈ s.powerset, ellentuckSet α A) = ellentuckSet ∅ (InfSubNat.appendFinset s A) := by
  ext X
  simp only [mem_iUnion, Finset.mem_powerset, exists_prop, ellentuckSet_empty, mem_infSubCube_iff,
    InfSubNat.coe_appendFinset]
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨α, hαs, hX⟩ n hnX
    rw [mem_ellentuckSet_iff_max_lt_min (hsA.mono_left hαs)] at hX
    rcases hX.2.1 hnX with hnA | hnα
    · exact Or.inr hnA
    · exact Or.inl (hαs hnα)
  · classical
    let α : Finset ℕ := s.filter (· ∈ X)
    have hαs : α ⊆ s := Finset.filter_subset _ _
    refine ⟨α, hαs, (mem_ellentuckSet_iff_max_lt_min (hsA.mono_left hαs)).mpr ⟨?_, ?_, ?_⟩⟩
    · intro n hnα
      exact (Finset.mem_filter.mp hnα).2
    · intro n hnX
      by_cases hns : n ∈ s
      · exact Or.inr (Finset.mem_filter.mpr ⟨hns, hnX⟩)
      · exact Or.inl ((hX hnX).resolve_left hns)
    · intro a ha b ⟨hbX, hbα⟩
      have has : a ∈ s := hαs ha
      have hbs : b ∉ s := fun hbs ↦ hbα (Finset.mem_filter.mpr ⟨hbs, hbX⟩)
      exact hsA a has b ((hX hbX).resolve_left hbs)

/-- A subset $P \subseteq ([\omega]^\omega)^d$ is an **Ellentuck $d$-cube** if
$P = \prod_{m < d} [s_m, A_m]$ with $s_m < A_m$ (`FinsetLtInfSub (s m) (A m)`) for every
$m < d$. -/
def IsEllentuckCube {d : ℕ∞} (P : Set (CubeIdx d → InfSubNat)) : Prop :=
  ∃ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
    (∀ m, FinsetLtInfSub (s m) (A m)) ∧ P = Set.univ.pi fun m ↦ ellentuckSet (s m) (A m)

/-- Definitional unfolding of `IsEllentuckCube`. -/
lemma isEllentuckCube_def {d : ℕ∞} (P : Set (CubeIdx d → InfSubNat)) :
    IsEllentuckCube P =
      (∃ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (s m) (A m)) ∧ P = Set.univ.pi fun m ↦ ellentuckSet (s m) (A m)) := by
  rfl

/-- Unfolding characterization of `IsEllentuckCube`. -/
@[simp, grind =]
lemma isEllentuckCube_iff {d : ℕ∞} {P : Set (CubeIdx d → InfSubNat)} :
    IsEllentuckCube P ↔
      ∃ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (s m) (A m)) ∧ P = Set.univ.pi fun m ↦ ellentuckSet (s m) (A m) := by
  exact Iff.rfl

/-- The family of all Ellentuck $d$-cubes in $([\omega]^\omega)^d$. -/
def ellentuckCubes (d : ℕ∞) : Set (Set (CubeIdx d → InfSubNat)) :=
  {P | IsEllentuckCube P}

/-- Definitional unfolding of `ellentuckCubes`. -/
lemma ellentuckCubes_def (d : ℕ∞) :
    ellentuckCubes d = {P | IsEllentuckCube P} := by
  rfl

/-- Membership characterization for `ellentuckCubes`. -/
@[simp, grind =]
lemma mem_ellentuckCubes_iff {d : ℕ∞} {P : Set (CubeIdx d → InfSubNat)} :
    P ∈ ellentuckCubes d ↔ IsEllentuckCube P := by
  exact Iff.rfl

/-- Every Ellentuck $d$-cube is nonempty. -/
lemma IsEllentuckCube.nonempty {d : ℕ∞} {P : Set (CubeIdx d → InfSubNat)}
    (hP : IsEllentuckCube P) : P.Nonempty := by
  rcases hP with ⟨s, A, hsA, rfl⟩
  exact Set.univ_pi_nonempty_iff.mpr fun m ↦ ellentuckSet_nonempty_of_finsetLtInfSub (hsA m)

/-- Every Ellentuck $d$-cube is closed in the Euclidean product topology. -/
lemma IsEllentuckCube.isClosed {d : ℕ∞} {P : Set (CubeIdx d → InfSubNat)}
    (hP : IsEllentuckCube P) : IsClosed P := by
  rcases hP with ⟨s, A, -, rfl⟩
  exact isClosed_set_pi fun m _ ↦ isClosed_ellentuckSet (s m) (A m)

/-- The whole space $([\omega]^\omega)^d$ is an Ellentuck $d$-cube. -/
lemma isEllentuckCube_univ (d : ℕ∞) :
    IsEllentuckCube (Set.univ : Set (CubeIdx d → InfSubNat)) :=
  ⟨fun _ ↦ ∅, fun _ ↦ InfSubNat.univ, fun _ ↦ finsetLtInfSub_empty _, by simp⟩

/-- The product-wise Ellentuck $(r^d)$-property on $([\omega]^\omega)^d$ (using the corrected
inclusion $V \subseteq S$ or $V \subseteq ([\omega]^\omega)^d \setminus S$). -/
abbrev IsMarczewskiR {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) : Prop :=
  IsMarczewskiBurstin (ellentuckCubes d) S

/-- Definitional unfolding of `IsMarczewskiR`. -/
lemma isMarczewskiR_def {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) :
    IsMarczewskiR S = IsMarczewskiBurstin (ellentuckCubes d) S := by
  rfl

/-- Unfolding characterization of `IsMarczewskiR`. -/
lemma isMarczewskiR_iff {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsMarczewskiR S ↔
      ∀ P ∈ ellentuckCubes d, ∃ Q ∈ ellentuckCubes d, Q ⊆ S ∩ P ∨ Q ⊆ Sᶜ ∩ P :=
  isMarczewskiBurstin_iff

/-- Subset-or-disjoint characterization of `IsMarczewskiR`. -/
lemma isMarczewskiR_iff_subset_or_disjoint {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsMarczewskiR S ↔
      ∀ P ∈ ellentuckCubes d, ∃ Q ∈ ellentuckCubes d, Q ⊆ P ∧ (Q ⊆ S ∨ Disjoint Q S) :=
  isMarczewskiBurstin_iff_subset_or_disjoint

/-- The product-wise nowhere $(r^d)$-property ($r^d_0$) on $([\omega]^\omega)^d$. -/
abbrev IsMarczewskiRNull {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) : Prop :=
  IsMarczewskiBurstinNull (ellentuckCubes d) S

/-- Definitional unfolding of `IsMarczewskiRNull`. -/
lemma isMarczewskiRNull_def {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) :
    IsMarczewskiRNull S = IsMarczewskiBurstinNull (ellentuckCubes d) S := by
  rfl

/-- Unfolding characterization of `IsMarczewskiRNull`. -/
lemma isMarczewskiRNull_iff {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsMarczewskiRNull S ↔ ∀ P ∈ ellentuckCubes d, ∃ Q ∈ ellentuckCubes d, Q ⊆ Sᶜ ∩ P :=
  isMarczewskiBurstinNull_iff

/-- Disjointness characterization of `IsMarczewskiRNull`. -/
lemma isMarczewskiRNull_iff_disjoint {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsMarczewskiRNull S ↔
      ∀ P ∈ ellentuckCubes d, ∃ Q ∈ ellentuckCubes d, Q ⊆ P ∧ Disjoint Q S :=
  isMarczewskiBurstinNull_iff_disjoint

/-- $(r^d)$-measurability of functions $([\omega]^\omega)^d \to Y$. -/
abbrev IsMarczewskiRMeasurable {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (f : (CubeIdx d → InfSubNat) → Y) : Prop :=
  IsMarczewskiBurstinMeasurable (ellentuckCubes d) f

/-- Definitional unfolding of `IsMarczewskiRMeasurable`. -/
lemma isMarczewskiRMeasurable_def {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (f : (CubeIdx d → InfSubNat) → Y) :
    IsMarczewskiRMeasurable f = IsMarczewskiBurstinMeasurable (ellentuckCubes d) f := by
  rfl

/-- Unfolding characterization of `IsMarczewskiRMeasurable`. -/
lemma isMarczewskiRMeasurable_iff {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} :
    IsMarczewskiRMeasurable f ↔ ∀ U : Set Y, IsOpen U → IsMarczewskiR (f ⁻¹' U) :=
  isMarczewskiBurstinMeasurable_iff

/-- Equivalence between `IsMarczewskiR` at $d = 1$ (transferred along `Homeomorph.funUnique`)
and `Descriptive.IsCompletelyRamsey`. -/
theorem isMarczewskiR_one_iff {A : Set InfSubNat} :
    IsMarczewskiR (d := 1) (Homeomorph.funUnique (CubeIdx 1) InfSubNat ⁻¹' A) ↔
      IsCompletelyRamsey A := by
  let e : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
  rw [isMarczewskiR_iff_subset_or_disjoint]
  let i0 : CubeIdx 1 := default
  have huniq : ∀ m : CubeIdx 1, m = i0 := fun m ↦ Subsingleton.elim m i0
  constructor
  · intro h
    let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
    let U₁ : Set InfSubNat :=
      ⋃ p ∈ {p : Finset ℕ × InfSubNat | FinsetLtInfSub p.1 p.2 ∧ ellentuckSet p.1 p.2 ⊆ A},
        ellentuckSet p.1 p.2
    let U₂ : Set InfSubNat :=
      ⋃ p ∈ {p : Finset ℕ × InfSubNat |
        FinsetLtInfSub p.1 p.2 ∧ Disjoint (ellentuckSet p.1 p.2) A}, ellentuckSet p.1 p.2
    have hU₁_open : IsOpen U₁ :=
      isOpen_biUnion fun p _ ↦ InfSubNat.isOpen_ellentuckTopology_ellentuckSet p.1 p.2
    have hU₁_sub : U₁ ⊆ A := iUnion₂_subset fun _ hp ↦ hp.2
    have hU₂_disj : Disjoint U₂ A := disjoint_iUnion₂_left.mpr fun _ hp ↦ hp.2
    have hcompl_null : IsRamseyNull (U₁ ∪ U₂)ᶜ := by
      rw [isRamseyNull_iff_isNowhereDense_ellentuckTopology]
      have hU_open : IsOpen (U₁ ∪ U₂) := hU₁_open.union <|
        isOpen_biUnion fun p _ ↦ InfSubNat.isOpen_ellentuckTopology_ellentuckSet p.1 p.2
      have hU_dense : Dense (U₁ ∪ U₂) := by
        rw [TopologicalSpace.IsTopologicalBasis.dense_iff
          InfSubNat.isTopologicalBasis_ellentuckBasis]
        rintro _ ⟨s, Y, hsY, rfl⟩ _
        let P : Set (CubeIdx 1 → InfSubNat) := Set.univ.pi fun _ ↦ ellentuckSet s Y
        obtain ⟨Q, ⟨t, B, htB, rfl⟩, hQP, hQA | hQD⟩ :=
          h P ⟨fun _ ↦ s, fun _ ↦ Y, fun _ ↦ hsY, rfl⟩
        · have hsub : ellentuckSet (t i0) (B i0) ⊆ ellentuckSet s Y := fun X hX ↦ by
            have hmemQ : (fun _ : CubeIdx 1 ↦ X) ∈
                Set.univ.pi fun m ↦ ellentuckSet (t m) (B m) := fun m _ ↦ by
              rw [huniq m]; exact hX
            exact hQP hmemQ i0 (mem_univ i0)
          have hsubA : ellentuckSet (t i0) (B i0) ⊆ A := fun X hX ↦ by
            have hmemQ : (fun _ : CubeIdx 1 ↦ X) ∈
                Set.univ.pi fun m ↦ ellentuckSet (t m) (B m) := fun m _ ↦ by
              rw [huniq m]; exact hX
            have hmemA : (fun _ : CubeIdx 1 ↦ X) ∈ e ⁻¹' A := hQA hmemQ
            simpa [e] using hmemA
          obtain ⟨X, hX⟩ := ellentuckSet_nonempty_of_finsetLtInfSub (htB i0)
          exact ⟨X, hsub hX, Or.inl (mem_biUnion (x := (t i0, B i0)) ⟨htB i0, hsubA⟩ hX)⟩
        · have hsub : ellentuckSet (t i0) (B i0) ⊆ ellentuckSet s Y := fun X hX ↦ by
            have hmemQ : (fun _ : CubeIdx 1 ↦ X) ∈
                Set.univ.pi fun m ↦ ellentuckSet (t m) (B m) := fun m _ ↦ by
              rw [huniq m]; exact hX
            exact hQP hmemQ i0 (mem_univ i0)
          have hdisjA : Disjoint (ellentuckSet (t i0) (B i0)) A :=
            disjoint_left.mpr fun X hX hXA ↦ by
              have hmemQ : (fun _ : CubeIdx 1 ↦ X) ∈
                  Set.univ.pi fun m ↦ ellentuckSet (t m) (B m) := fun m _ ↦ by
                rw [huniq m]; exact hX
              exact Set.disjoint_left.mp hQD hmemQ (by simpa [e] using hXA)
          obtain ⟨X, hX⟩ := ellentuckSet_nonempty_of_finsetLtInfSub (htB i0)
          exact ⟨X, hsub hX, Or.inr (mem_biUnion (x := (t i0, B i0)) ⟨htB i0, hdisjA⟩ hX)⟩
      exact hU_open.isClosed_compl.isNowhereDense_iff.mpr (by
        rw [interior_compl, hU_dense.closure_eq, compl_univ])
    have hdiff_null : IsRamseyNull (A \ U₁) := hcompl_null.mono fun x ⟨hxA, hxU₁⟩ hU ↦
      hU.elim hxU₁ fun hxU₂ ↦ Set.disjoint_left.mp hU₂_disj hxU₂ hxA
    have hA_eq : A = U₁ ∪ (A \ U₁) := (Set.union_sdiff_cancel hU₁_sub).symm
    rw [hA_eq]
    exact (isCompletelyRamsey_of_isOpen_ellentuckTopology hU₁_open).union
      hdiff_null.isCompletelyRamsey
  · intro h P hP
    rcases hP with ⟨s, Y, hsY, rfl⟩
    obtain ⟨Z, hZY, hZA | hZD⟩ := h (s i0) (Y i0) (hsY i0)
    · refine ⟨Set.univ.pi fun _ ↦ ellentuckSet (s i0) Z,
        ⟨fun _ ↦ s i0, fun _ ↦ Z, fun _ ↦ (hsY i0).mono_right hZY, rfl⟩, ?_, ?_⟩
      · intro f hf m _
        rw [huniq m]
        exact ellentuckSet_mono_right (s i0) hZY (hf i0 (mem_univ i0))
      · left
        intro f hf
        have hmemA : e f ∈ A := hZA (hf i0 (mem_univ i0))
        exact hmemA
    · refine ⟨Set.univ.pi fun _ ↦ ellentuckSet (s i0) Z,
        ⟨fun _ ↦ s i0, fun _ ↦ Z, fun _ ↦ (hsY i0).mono_right hZY, rfl⟩, ?_, ?_⟩
      · intro f hf m _
        rw [huniq m]
        exact ellentuckSet_mono_right (s i0) hZY (hf i0 (mem_univ i0))
      · right
        rw [disjoint_left]
        intro f hf hfA
        exact Set.disjoint_left.mp hZD (hf i0 (mem_univ i0)) hfA

/-- Equivalence between `IsMarczewskiRNull` at $d = 1$ (transferred along
`Homeomorph.funUnique`) and `Descriptive.IsRamseyNull`. -/
theorem isMarczewskiRNull_one_iff {A : Set InfSubNat} :
    IsMarczewskiRNull (d := 1) (Homeomorph.funUnique (CubeIdx 1) InfSubNat ⁻¹' A) ↔
      IsRamseyNull A := by
  let e : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
  rw [isMarczewskiRNull_iff_disjoint]
  let i0 : CubeIdx 1 := default
  have huniq : ∀ m : CubeIdx 1, m = i0 := fun m ↦ Subsingleton.elim m i0
  constructor
  · intro h
    rw [isRamseyNull_iff_isNowhereDense_ellentuckTopology]
    let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
    let U : Set InfSubNat :=
      ⋃ p ∈ {p : Finset ℕ × InfSubNat |
        FinsetLtInfSub p.1 p.2 ∧ Disjoint (ellentuckSet p.1 p.2) A}, ellentuckSet p.1 p.2
    have hU_open : IsOpen U :=
      isOpen_biUnion fun p _ ↦ InfSubNat.isOpen_ellentuckTopology_ellentuckSet p.1 p.2
    have hU_disj : Disjoint U A := disjoint_iUnion₂_left.mpr fun _ hp ↦ hp.2
    have hU_dense : Dense U := by
      rw [TopologicalSpace.IsTopologicalBasis.dense_iff
        InfSubNat.isTopologicalBasis_ellentuckBasis]
      rintro _ ⟨s, Y, hsY, rfl⟩ _
      let P : Set (CubeIdx 1 → InfSubNat) := Set.univ.pi fun _ ↦ ellentuckSet s Y
      obtain ⟨Q, ⟨t, B, htB, rfl⟩, hQP, hQD⟩ :=
        h P ⟨fun _ ↦ s, fun _ ↦ Y, fun _ ↦ hsY, rfl⟩
      have hsub : ellentuckSet (t i0) (B i0) ⊆ ellentuckSet s Y := fun X hX ↦ by
        have hmemQ : (fun _ : CubeIdx 1 ↦ X) ∈
            Set.univ.pi fun m ↦ ellentuckSet (t m) (B m) := fun m _ ↦ by
          rw [huniq m]; exact hX
        exact hQP hmemQ i0 (mem_univ i0)
      have hdisjA : Disjoint (ellentuckSet (t i0) (B i0)) A :=
        disjoint_left.mpr fun X hX hXA ↦ by
          have hmemQ : (fun _ : CubeIdx 1 ↦ X) ∈
              Set.univ.pi fun m ↦ ellentuckSet (t m) (B m) := fun m _ ↦ by
            rw [huniq m]; exact hX
          exact disjoint_left.mp hQD hmemQ (by simpa [e] using hXA)
      obtain ⟨X, hX⟩ := ellentuckSet_nonempty_of_finsetLtInfSub (htB i0)
      exact ⟨X, hsub hX, mem_biUnion (x := (t i0, B i0)) ⟨htB i0, hdisjA⟩ hX⟩
    have hA_sub : A ⊆ Uᶜ := subset_compl_iff_disjoint_left.mpr hU_disj
    have hUc_nwd : IsNowhereDense Uᶜ :=
      hU_open.isClosed_compl.isNowhereDense_iff.mpr
        (by rw [interior_compl, hU_dense.closure_eq]; simp)
    exact hUc_nwd.mono hA_sub
  · intro h P hP
    rcases hP with ⟨s, Y, hsY, rfl⟩
    obtain ⟨Z, hZY, hZD⟩ := h (s i0) (Y i0) (hsY i0)
    refine ⟨Set.univ.pi fun _ ↦ ellentuckSet (s i0) Z,
      ⟨fun _ ↦ s i0, fun _ ↦ Z, fun _ ↦ (hsY i0).mono_right hZY, rfl⟩, ?_, ?_⟩
    · intro f hf m _
      rw [huniq m]
      exact ellentuckSet_mono_right (s i0) hZY (hf i0 (mem_univ i0))
    · rw [disjoint_left]
      intro f hf hfA
      exact disjoint_left.mp hZD (hf i0 (mem_univ i0)) hfA

end EllentuckCubes

section MetricSigmaDiscreteRefinement

/-- Every pseudometric space $Y$ is strongly developed by the sequence of covers by open balls of
radius $1/(n+1)$, hence admits a $\sigma$-discrete open cover of arbitrary prescribed extended
diameter bound $\varepsilon > 0$. -/
theorem exists_sigmaDiscrete_open_cover_ediam_le {Y : Type*} [PseudoMetricSpace Y]
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ℱ : ℕ → Set (Set Y),
      (∀ n : ℕ, TopologicalSpace.IsDiscreteCollection (ℱ n)) ∧
      (∀ n : ℕ, ∀ U ∈ ℱ n, IsOpen U ∧ Metric.ediam U ≤ ε) ∧
      (⋃ n : ℕ, ⋃₀ (ℱ n)) = Set.univ := by
  let 𝒰 : ℕ → Set (Set Y) := fun n ↦ range fun y : Y ↦ Metric.ball y (1 / ((n : ℝ) + 1))
  have hdev : TopologicalSpace.IsStrongDevelopment 𝒰 := by
    refine ⟨fun n ↦ ⟨?_, ?_⟩, fun x W hxW ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩; exact Metric.isOpen_ball
    · exact eq_univ_iff_forall.mpr fun y ↦ mem_sUnion.mpr
        ⟨Metric.ball y (1 / ((n : ℝ) + 1)), mem_range_self y, Metric.mem_ball_self (by positivity)⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hxW
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < δ / 3)
      refine ⟨Metric.ball x (1 / ((n : ℝ) + 1)), Metric.ball_mem_nhds x (by positivity), n,
        fun w hw ↦ hball ?_⟩
      rcases mem_sUnion.mp hw with ⟨U, ⟨⟨y, rfl⟩, z, hzx, hzy⟩, hwy⟩
      rw [Metric.mem_ball] at hzx hzy hwy ⊢
      linarith [dist_triangle w z x, dist_triangle w y z, dist_comm y z]
  obtain ⟨ℬ, hℬbas, ℱ₀, rfl, hℱ₀_disc⟩ :=
    TopologicalSpace.exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment hdev
  let ℱ : ℕ → Set (Set Y) := fun n ↦ {U ∈ ℱ₀ n | Metric.ediam U ≤ ε}
  refine ⟨ℱ, fun n ↦ (hℱ₀_disc n).mono (sep_subset _ _), fun n U hU ↦ ⟨?_, hU.2⟩, ?_⟩
  · exact hℬbas.isOpen (mem_iUnion.mpr ⟨n, hU.1⟩)
  · refine eq_univ_iff_forall.mpr fun y ↦ ?_
    let δ : ℝ≥0∞ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
    have hy_open : IsOpen (Metric.eball y δ) := Metric.isOpen_eball
    obtain ⟨U, hUB, hyU, hU_sub⟩ :=
      hℬbas.exists_subset_of_mem_open (Metric.mem_eball_self hδ) hy_open
    obtain ⟨n, hn⟩ := mem_iUnion.mp hUB
    have hU_diam : Metric.ediam U ≤ ε := calc
      Metric.ediam U ≤ Metric.ediam (Metric.eball y δ) := Metric.ediam_mono hU_sub
      _ ≤ 2 * δ := Metric.ediam_eball_le
      _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le
      _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
    exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨U, ⟨hn, hU_diam⟩, hyU⟩⟩

end MetricSigmaDiscreteRefinement

section LiteralEllentuckErratum

/-- Literal reversed-inclusion variant of the $(r^d)$-property requiring every Ellentuck $d$-cube
$U$ to contain an Ellentuck $d$-cube $V \subseteq U$ with $S \subseteq V$ or
$S \subseteq ([\omega]^\omega)^d \setminus V$. -/
def LiteralIsMarczewskiR {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) : Prop :=
  ∀ U ∈ ellentuckCubes d, ∃ V ∈ ellentuckCubes d,
    V ⊆ U ∧ (S ⊆ V ∨ S ⊆ (Set.univ : Set (CubeIdx d → InfSubNat)) \ V)

/-- Counterexample refuting `LiteralIsMarczewskiR`: for every nonzero dimension $0 < d$, the clopen
set $S = \{f \mid 0 \in f(0)\}$ satisfies `IsMarczewskiR` yet fails `LiteralIsMarczewskiR`. -/
theorem not_literalIsMarczewskiR_zero_mem {d : ℕ∞} (hd : 0 < d) :
    let i0 : CubeIdx d := ⟨0, hd⟩
    let S : Set (CubeIdx d → InfSubNat) := {f | 0 ∈ f i0}
    IsMarczewskiR S ∧ ¬ LiteralIsMarczewskiR S := by
  intro i0 S
  refine ⟨?_, fun hLit ↦ ?_⟩
  · rw [isMarczewskiR_iff]
    rintro U ⟨s, A, hsA, rfl⟩
    by_cases h0s : 0 ∈ s i0
    · refine ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) (A m),
        ⟨s, A, hsA, rfl⟩, Or.inl (subset_inter ?_ Subset.rfl)⟩
      intro f hf
      exact (hf i0 (mem_univ i0)).1.subset h0s
    · refine ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) ((A m).dropUpTo 0),
        ⟨s, fun m ↦ (A m).dropUpTo 0,
          fun m ↦ (hsA m).mono_right ((A m).dropUpTo_subset 0), rfl⟩,
        Or.inr (subset_inter ?_ ?_)⟩
      · intro f hf hfS
        have h0f : 0 ∈ f i0 := hfS
        have hdrop := ((hf i0 (mem_univ i0)).2 ⟨h0f, h0s⟩).2
        exact Nat.not_lt_zero 0 hdrop
      · intro f hf m _
        exact ellentuckSet_mono_right (s m) ((A m).dropUpTo_subset 0) (hf m (mem_univ m))
  · let U : Set (CubeIdx d → InfSubNat) :=
      Set.univ.pi fun m ↦ ellentuckSet (if m = i0 then {0} else ∅)
        (if m = i0 then InfSubNat.Ici 2 else InfSubNat.univ)
    have hU : U ∈ ellentuckCubes d := by
      refine ⟨fun m ↦ if m = i0 then {0} else ∅,
        fun m ↦ if m = i0 then InfSubNat.Ici 2 else InfSubNat.univ, fun m ↦ ?_, rfl⟩
      by_cases hm : m = i0
      · simp only [hm, ↓reduceIte]
        intro a ha b hb
        simp only [Finset.mem_singleton] at ha
        have hb' : 2 ≤ b := InfSubNat.mem_Ici.mp hb
        omega
      · simp [hm]
    obtain ⟨V, ⟨t, B, htB, rfl⟩, hVU, hS_sub | hS_compl⟩ := hLit U hU
    · let f0 : CubeIdx d → InfSubNat := fun _ ↦ InfSubNat.univ
      have hf0S : f0 ∈ S := InfSubNat.mem_univ 0
      have hf0U : f0 ∈ U := hVU (hS_sub hf0S)
      have h1_mem : 1 ∈ InfSubNat.Ici 2 := by
        simpa [U, f0] using (hf0U i0 (mem_univ i0)).2
          ⟨InfSubNat.mem_univ 1, by simp⟩
      exact absurd (InfSubNat.mem_Ici.mp h1_mem) (by decide)
    · obtain ⟨g, hgV⟩ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (B m)).Nonempty :=
        Set.univ_pi_nonempty_iff.mpr fun m ↦ ellentuckSet_nonempty_of_finsetLtInfSub (htB m)
      have hgU : g ∈ U := hVU hgV
      have hgS : g ∈ S := by
        have h0g : (0 : ℕ) ∈ g i0 := by
          have hinit := (hgU i0 (mem_univ i0)).1
          simp only [↓reduceIte] at hinit
          exact hinit.subset (Finset.mem_singleton_self 0)
        exact h0g
      exact (hS_compl hgS).2 hgV

end LiteralEllentuckErratum

end Papers.arxiv_2506_06458
