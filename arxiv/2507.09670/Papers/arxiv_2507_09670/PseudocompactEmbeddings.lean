module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09670.Preliminaries
public import Papers.arxiv_2507_09670.AscoliCharacterizations
public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import PaperLib.Topology.Compactification.DieudonneCompletion
public import PaperLib.Topology.Compactification.StoneCechChar
public import PaperLib.Topology.Compactness.SelectiveCompactness
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Compactness.CorsonSigma
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import PaperLib.Topology.Cardinal.ProductWeightCellularity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.TietzeExtension

/-!
# Pseudocompact Embeddings, Non-$k_{\mathbb{R}}$ Ascoli Spaces, and $s_{\mathbb{R}}$-Products

This module formalizes the second half of Section 3 (lines 661--752) of Gabriyelyan and
Reznichenko, *"Functions on products $X \times Y$ with applications to Ascoli spaces,
$k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces"* (`arXiv:2507.09670`), proving all results
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pseudocompactness diagram and characterization**: all implications connecting
   $\omega$-boundedness, sequential compactness, total countable compactness, near sequential
   compactness, countable compactness, selective $\omega$-boundedness, pseudocompactness, and
   the (sequentially) Ascoli property (Gabriyelyan 2020, Theorem 1.2).
2. **Countable-support $\Sigma$-product `countableSupportCube`**: density, sequential compactness,
   $\omega$-boundedness, Glicksberg continuous-extension equivalence with
   $\beta S \simeq [0, 1]^\Lambda$, and application of `t_completion_Ascoli` to subspaces
   $S \cup X \subseteq [0, 1]^\Lambda$.
3. **Pseudocompact Ascoli spaces that are not $k_{\mathbb{R}}$-spaces**
   (`p_Ascoli_non_kR_pseudocompact`): for
   $\aleph_1 < |\Lambda|$ and any $X \subseteq [1/2, 1]^\Lambda$, $Y = S \cup X$ is pseudocompact
   and Ascoli, every compact $K \subseteq Y$ splits into compact parts $K \cap S$ and $K \cap X$,
   $X$ is closed in $Y$, and when $X \neq \emptyset$ the indicator $\mathbf{1}_X$ is
   $k$-continuous but discontinuous so $Y$ is not a $k_{\mathbb{R}}$-space.
4. **Closed $C^*$-embeddings into pseudocompact Ascoli non-$k_{\mathbb{R}}$ spaces**
   (`t_Tych_embed_ps_Ascoli`) and **weight-preserving closed
   embeddings into pseudocompact Ascoli non-$k_{\mathbb{R}}$ spaces** (`t_Tych_embed_ps_Ascoli_2`).
5. **Counterexamples separating $s_{\mathbb{R}}$-spaces from $k$-spaces** (`rem_kR_1_i` and
   `rem_kR_1_ii`): $\omega_1^{\aleph_2}$ is an $\omega$-bounded
   $s_{\mathbb{R}}$-space that is not a $k$-space, and
   $([0, 1]^{\omega_1} \setminus \{\mathbf{0}\})^{\omega_1}$ is a pseudocompact
   $s_{\mathbb{R}}$-space of weight $\aleph_1$ that is not a $k$-space.
-/

public section

namespace Papers.arxiv_2507_09670

open TopologicalSpace Filter Topology Set
open scoped Cardinal

universe u v

/-! ### 1. Pseudocompactness diagram and Gabriyelyan 2020 Theorem 1.2 -/

section PseudocompactnessHierarchy

/-- Every $\omega$-bounded space is totally countably compact. -/
theorem omegaBoundedSpace_to_totallyCountablyCompactSpace (X : Type*) [TopologicalSpace X]
    [OmegaBoundedSpace X] : TotallyCountablyCompactSpace X :=
  OmegaBoundedSpace.toTotallyCountablyCompactSpace

/-- Every totally countably compact space is countably compact. -/
theorem totallyCountablyCompactSpace_to_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [TotallyCountablyCompactSpace X] : CountablyCompactSpace X :=
  TotallyCountablyCompactSpace.toCountablyCompactSpace

/-- Every countably compact space is pseudocompact. -/
theorem countablyCompactSpace_to_isPseudocompact {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : IsPseudocompact X :=
  CountablyCompactSpace.toIsPseudocompact

/-- Every totally countably compact space is selectively $\omega$-bounded (diagram arrow in
Section 3 of `arXiv:2507.09670`). -/
theorem totallyCountablyCompactSpace_to_selectivelyOmegaBoundedSpace (X : Type*)
    [TopologicalSpace X] [TotallyCountablyCompactSpace X] : SelectivelyOmegaBoundedSpace X := by
  intro U _ hUne _
  choose x hxU using hUne
  obtain ⟨φ, hφ, hK⟩ := TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure x
  refine ⟨φ, closure (Set.range (x ∘ φ)), hφ, hK, fun k ↦ ?_⟩
  exact ⟨x (φ k), subset_closure ⟨k, rfl⟩, hxU (φ k)⟩

/-- Every Hausdorff sequentially compact space is totally countably compact. -/
theorem seqCompactSpace_to_totallyCountablyCompactSpace {X : Type*} [TopologicalSpace X]
    [T2Space X] [SeqCompactSpace X] : TotallyCountablyCompactSpace X :=
  SeqCompactSpace.toTotallyCountablyCompactSpace

/-- Every sequentially compact space is near sequentially compact. -/
theorem seqCompactSpace_to_nearSequentiallyCompactSpace {X : Type*} [TopologicalSpace X]
    [SeqCompactSpace X] : NearSequentiallyCompactSpace X :=
  SeqCompactSpace.toNearSequentiallyCompactSpace

/-- Every near sequentially compact space is selectively $\omega$-bounded. -/
theorem nearSequentiallyCompactSpace_to_selectivelyOmegaBoundedSpace {X : Type*}
    [TopologicalSpace X] (h : NearSequentiallyCompactSpace X) : SelectivelyOmegaBoundedSpace X :=
  h.toSelectivelyOmegaBoundedSpace

/-- Every selectively $\omega$-bounded space is pseudocompact. -/
theorem selectivelyOmegaBoundedSpace_to_isPseudocompact {X : Type*} [TopologicalSpace X]
    (h : SelectivelyOmegaBoundedSpace X) : IsPseudocompact X :=
  h.toIsPseudocompact

/-- Every Tychonoff selectively $\omega$-bounded space is an Ascoli space. -/
theorem selectivelyOmegaBoundedSpace_to_isAscoliSpace {X : Type*} [TopologicalSpace X]
    [T35Space X] (h : SelectivelyOmegaBoundedSpace X) : IsAscoliSpace X := by
  classical
  rw [isAscoliSpace_iff]
  refine ⟨inferInstance, fun K hK ↦ ?_⟩
  have hrangeK : (⇑) '' K = Set.range (fun f : K ↦ (f.1 : X → ℝ)) := by
    ext g; simp
  rw [hrangeK]
  dsimp only [Set.Equicontinuous]
  rw [← equicontinuous_iff_range]
  intro x₀
  by_contra hnot
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ (U : Set X), IsOpen U → x₀ ∈ U →
      ∃ (V U' : Set X) (f : C(X, ℝ)),
        IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
          Disjoint V U' ∧ f ∈ K ∧
          (∀ x ∈ V, 3 * ε / 4 < |f x - f x₀|) ∧
          (∀ x ∈ U', |f x - f x₀| < ε / 4) := by
    intro U hUo hx₀U
    have hex1 : ∃ x₁ ∈ U, ∃ f ∈ K, ¬dist (f x₀) (f x₁) < ε := by
      by_contra hnot_ex
      push Not at hnot_ex
      refine hbad (Filter.eventually_of_mem (hUo.mem_nhds hx₀U) fun x hxU hdist ↦ ?_)
      push Not at hdist
      obtain ⟨g, hgdist⟩ := hdist
      exact hgdist (hnot_ex x hxU g.1 g.2)
    obtain ⟨x₁, hx₁U, f₀, hf₀K, hdist⟩ := hex1
    rw [not_lt, Real.dist_eq, abs_sub_comm] at hdist
    have hx₁_ne : x₁ ≠ x₀ := by
      rintro rfl
      simp at hdist
      linarith
    obtain ⟨O₁, O₀, hO₁o, hO₀o, hx₁O₁, hx₀O₀, hdisjO⟩ := t2_separation hx₁_ne
    let W₁ : Set X := {x : X | |f₀ x - f₀ x₁| < ε / 4}
    let W₀ : Set X := {x : X | |f₀ x - f₀ x₀| < ε / 4}
    have hW₁o : IsOpen W₁ := isOpen_lt (f₀.continuous.sub continuous_const).abs continuous_const
    have hW₀o : IsOpen W₀ := isOpen_lt (f₀.continuous.sub continuous_const).abs continuous_const
    refine ⟨U ∩ O₁ ∩ W₁, U ∩ O₀ ∩ W₀, f₀,
      (hUo.inter hO₁o).inter hW₁o,
      ⟨x₁, ⟨hx₁U, hx₁O₁⟩, by simp [W₁]; linarith⟩,
      inter_subset_left.trans inter_subset_left,
      (hUo.inter hO₀o).inter hW₀o,
      ⟨⟨hx₀U, hx₀O₀⟩, by simp [W₀]; linarith⟩,
      inter_subset_left.trans inter_subset_left, ?_, hf₀K, ?_, ?_⟩
    · refine hdisjO.mono ?_ ?_
      · exact inter_subset_left.trans inter_subset_right
      · exact inter_subset_left.trans inter_subset_right
    · intro x hx
      have hxW₁ : |f₀ x - f₀ x₁| < ε / 4 := hx.2
      have htri : |f₀ x₁ - f₀ x₀| ≤ |f₀ x - f₀ x₁| + |f₀ x - f₀ x₀| := by
        rw [abs_sub_comm (f₀ x) (f₀ x₁)]
        exact abs_sub_le (f₀ x₁) (f₀ x) (f₀ x₀)
      linarith
    · intro x hx
      exact hx.2
  let Data := Σ (U : Set X), {h : IsOpen U // x₀ ∈ U}
  have hstep' : ∀ (d : Data), ∃ (V : Set X) (d' : Data) (f : C(X, ℝ)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ d.1 ∧ d'.1 ⊆ d.1 ∧ Disjoint V d'.1 ∧ f ∈ K ∧
        (∀ x ∈ V, 3 * ε / 4 < |f x - f x₀|) ∧ (∀ x ∈ d'.1, |f x - f x₀| < ε / 4) := by
    intro d
    obtain ⟨V, U', f, hVo, hVne, hVU, hU'o, hx₀U', hU'U, hdisj, hfK, hfar, hnear⟩ :=
      hstep d.1 d.2.1 d.2.2
    exact ⟨V, ⟨U', ⟨hU'o, hx₀U'⟩⟩, f, hVo, hVne, hVU, hU'U, hdisj, hfK, hfar, hnear⟩
  let d0 : Data := ⟨univ, ⟨isOpen_univ, mem_univ x₀⟩⟩
  let next : Data → Data × Set X × C(X, ℝ) := fun d ↦
    let s := hstep' d
    ⟨s.choose_spec.choose, s.choose, s.choose_spec.choose_spec.choose⟩
  have hnext : ∀ d : Data,
      IsOpen (next d).2.1 ∧ (next d).2.1.Nonempty ∧ (next d).2.1 ⊆ d.1 ∧
        (next d).1.1 ⊆ d.1 ∧ Disjoint (next d).2.1 (next d).1.1 ∧ (next d).2.2 ∈ K ∧
        (∀ x ∈ (next d).2.1, 3 * ε / 4 < |(next d).2.2 x - (next d).2.2 x₀|) ∧
        (∀ x ∈ (next d).1.1, |(next d).2.2 x - (next d).2.2 x₀| < ε / 4) := by
    intro d
    exact (hstep' d).choose_spec.choose_spec.choose_spec
  let seq : ℕ → Data × Set X × C(X, ℝ) :=
    Nat.rec (next d0) fun _ prev ↦ next prev.1
  let Useq : ℕ → Set X
    | 0 => univ
    | n + 1 => (seq n).1.1
  have hU_open : ∀ n, IsOpen (Useq n)
    | 0 => isOpen_univ
    | n + 1 => (seq n).1.2.1
  have hx₀_U : ∀ n, x₀ ∈ Useq n
    | 0 => mem_univ x₀
    | n + 1 => (seq n).1.2.2
  let V : ℕ → Set X := fun n ↦ (seq n).2.1
  let f : ℕ → C(X, ℝ) := fun n ↦ (seq n).2.2
  have hV_prop : ∀ n : ℕ,
      IsOpen (V n) ∧ (V n).Nonempty ∧ V n ⊆ Useq n ∧ Useq (n + 1) ⊆ Useq n ∧
        Disjoint (V n) (Useq (n + 1)) ∧ f n ∈ K ∧
        (∀ x ∈ V n, 3 * ε / 4 < |f n x - f n x₀|) ∧
        (∀ x ∈ Useq (n + 1), |f n x - f n x₀| < ε / 4) := by
    intro n
    cases n with
    | zero => exact hnext d0
    | succ n => exact hnext (seq n).1
  have hU_anti : Antitone Useq :=
    antitone_nat_of_succ_le fun n ↦ (hV_prop n).2.2.2.1
  have hV_disj : Pairwise (Function.onFun Disjoint V) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    exact (hV_prop m).2.2.2.2.1.mono_right
      ((hV_prop n).2.2.1.trans (hU_anti (Nat.succ_le_of_lt hlt)))
  obtain ⟨φ, L, hφ, hL, hLV⟩ :=
    h V (fun n ↦ (hV_prop n).1) (fun n ↦ (hV_prop n).2.1) hV_disj
  choose y hyL hyV using hLV
  let M : Set X := insert x₀ L
  have hM : IsCompact M := hL.insert x₀
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let res : C(X, ℝ) → C(M, ℝ) := fun g ↦ g.restrict M
  have hres_cont : Continuous res := ContinuousMap.continuous_restrict M
  have hKM : IsCompact (res '' K) := hK.image hres_cont
  have hseq_sub : ∀ k : ℕ, res (f (φ k)) ∈ res '' K :=
    fun k ↦ ⟨f (φ k), (hV_prop (φ k)).2.2.2.2.2.1, rfl⟩
  obtain ⟨g₀, -, ψ, hψ, hlim⟩ := hKM.isSeqCompact hseq_sub
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hlim (ε / 8) (by linarith)
  have hj0 := hj j le_rfl
  have hj1 := hj (j + 1) (Nat.le_succ j)
  have hdist_f : dist (res (f (φ (ψ (j + 1))))) (res (f (φ (ψ j)))) < ε / 4 := by
    calc
      dist (res (f (φ (ψ (j + 1))))) (res (f (φ (ψ j)))) ≤
          dist (res (f (φ (ψ (j + 1))))) g₀ + dist (res (f (φ (ψ j)))) g₀ :=
        dist_triangle_right _ _ _
      _ < ε / 8 + ε / 8 := add_lt_add hj1 hj0
      _ = ε / 4 := by ring
  let m₀ : M := ⟨x₀, mem_insert x₀ L⟩
  let my : M := ⟨y (ψ (j + 1)), mem_insert_of_mem x₀ (hyL (ψ (j + 1)))⟩
  have hx₀_close : |f (φ (ψ (j + 1))) x₀ - f (φ (ψ j)) x₀| < ε / 4 := by
    have hle := ContinuousMap.dist_apply_le_dist (f := res (f (φ (ψ (j + 1)))))
      (g := res (f (φ (ψ j)))) m₀
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle hdist_f
  have hy_close : |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ j)) (y (ψ (j + 1)))| < ε / 4 := by
    have hle := ContinuousMap.dist_apply_le_dist (f := res (f (φ (ψ (j + 1)))))
      (g := res (f (φ (ψ j)))) my
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle hdist_f
  have hy_in_U : y (ψ (j + 1)) ∈ Useq (φ (ψ j) + 1) := by
    have hlt_idx : φ (ψ j) + 1 ≤ φ (ψ (j + 1)) :=
      Nat.succ_le_of_lt (hφ (hψ (Nat.lt_succ_self j)))
    exact hU_anti hlt_idx ((hV_prop (φ (ψ (j + 1)))).2.2.1 (hyV (ψ (j + 1))))
  have hprev_small : |f (φ (ψ j)) (y (ψ (j + 1))) - f (φ (ψ j)) x₀| < ε / 4 :=
    (hV_prop (φ (ψ j))).2.2.2.2.2.2.2 (y (ψ (j + 1))) hy_in_U
  have hcur_big : 3 * ε / 4 < |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ (j + 1))) x₀| :=
    (hV_prop (φ (ψ (j + 1)))).2.2.2.2.2.2.1 (y (ψ (j + 1))) (hyV (ψ (j + 1)))
  have htri :
      |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ (j + 1))) x₀| ≤
        |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ j)) (y (ψ (j + 1)))| +
          (|f (φ (ψ j)) (y (ψ (j + 1))) - f (φ (ψ j)) x₀| +
            |f (φ (ψ j)) x₀ - f (φ (ψ (j + 1))) x₀|) := by
    calc
      |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ (j + 1))) x₀| ≤
          |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ j)) (y (ψ (j + 1)))| +
            |f (φ (ψ j)) (y (ψ (j + 1))) - f (φ (ψ (j + 1))) x₀| :=
        abs_sub_le _ _ _
      _ ≤ |f (φ (ψ (j + 1))) (y (ψ (j + 1))) - f (φ (ψ j)) (y (ψ (j + 1)))| +
            (|f (φ (ψ j)) (y (ψ (j + 1))) - f (φ (ψ j)) x₀| +
              |f (φ (ψ j)) x₀ - f (φ (ψ (j + 1))) x₀|) := by
        gcongr
        exact abs_sub_le _ _ _
  rw [abs_sub_comm (f (φ (ψ j)) x₀)] at htri
  linarith

/-- Every Tychonoff selectively $\omega$-bounded space is sequentially Ascoli. -/
theorem selectivelyOmegaBoundedSpace_to_isSeqAscoliSpace {X : Type*} [TopologicalSpace X]
    [T35Space X] (h : SelectivelyOmegaBoundedSpace X) : IsSeqAscoliSpace X :=
  (selectivelyOmegaBoundedSpace_to_isAscoliSpace h).isSeqAscoliSpace

/-- **Gabriyelyan (2020), Theorem 1.2**: a Tychonoff pseudocompact sequentially Ascoli space is
selectively $\omega$-bounded. -/
theorem selectivelyOmegaBoundedSpace_of_isPseudocompact_of_isSeqAscoliSpace {X : Type*}
    [TopologicalSpace X] [T35Space X] (hps : IsPseudocompact X) (hseq : IsSeqAscoliSpace X) :
    SelectivelyOmegaBoundedSpace X := by
  classical
  intro U hUo hUne hUdisj
  by_contra hnot
  push Not at hnot
  have hfin_K : ∀ K : Set X, IsCompact K → {n : ℕ | (K ∩ U n).Nonempty}.Finite := by
    intro K hK
    by_contra hinf
    change {n : ℕ | (K ∩ U n).Nonempty}.Infinite at hinf
    obtain ⟨k, hk⟩ := hnot (Nat.nth (fun n ↦ (K ∩ U n).Nonempty)) K
      (Nat.nth_strictMono hinf) hK
    exact Set.not_nonempty_iff_eq_empty.mpr hk (Nat.nth_mem_of_infinite hinf k)
  choose x hxU using hUne
  have hcr_ex : ∀ n : ℕ, ∃ g : X → unitInterval,
      Continuous g ∧ g (x n) = 1 ∧ Set.EqOn g 0 (U n)ᶜ := by
    intro n
    obtain ⟨g, hg_cont, hg0, hg1⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen (x n) (U n) (hUo n) (hxU n)
    refine ⟨fun y ↦ ⟨1 - (g y : ℝ), sub_nonneg.mpr (g y).2.2, sub_le_self _ (g y).2.1⟩,
      Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.comp hg_cont)) _,
      ?_, ?_⟩
    · ext; simp [hg0]
    · intro y hy
      ext
      have hgy : (g y : ℝ) = 1 := congrArg Subtype.val (hg1 hy)
      simp [hgy]
  choose g hg_cont hg_one hg_zero using hcr_ex
  let f : ℕ → C(X, ℝ) := fun n ↦ ⟨fun y ↦ (g n y : ℝ), continuous_subtype_val.comp (hg_cont n)⟩
  have hf_tend : Tendsto f atTop (@nhds C(X, ℝ) ContinuousMap.compactOpen 0) := by
    rw [ContinuousMap.nhds_compactOpen, Filter.tendsto_iInf]
    intro K
    rw [Filter.tendsto_iInf]
    intro hK
    rw [Filter.tendsto_iInf]
    intro W
    rw [Filter.tendsto_iInf]
    intro hW
    rw [Filter.tendsto_iInf]
    intro h0W
    rw [Filter.tendsto_principal]
    have hfin := hfin_K K hK
    by_cases hne : {n : ℕ | (K ∩ U n).Nonempty}.Nonempty
    · obtain ⟨B, hB⟩ := hfin.bddAbove
      refine eventually_atTop.mpr ⟨B + 1, fun n hn y hyK ↦ ?_⟩
      have hy_notU : y ∉ U n := by
        intro hyU
        have hle : n ≤ B := hB ⟨y, hyK, hyU⟩
        omega
      have hfn0 : f n y = 0 := by
        change ((g n y : unitInterval) : ℝ) = 0
        have hg0 : g n y = 0 := hg_zero n hy_notU
        simp [hg0]
      rw [hfn0]
      exact h0W hyK
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine Filter.Eventually.of_forall fun n y hyK ↦ ?_
      have hy_notU : y ∉ U n := by
        intro hyU
        have hmem : n ∈ {n : ℕ | (K ∩ U n).Nonempty} := ⟨y, hyK, hyU⟩
        rw [hne] at hmem
        exact hmem
      have hfn0 : f n y = 0 := by
        change ((g n y : unitInterval) : ℝ) = 0
        have hg0 : g n y = 0 := hg_zero n hy_notU
        simp [hg0]
      rw [hfn0]
      exact h0W hyK
  have hequi : Equicontinuous fun n : ℕ ↦ ⇑(f n) :=
    (isSeqAscoliSpace_iff.mp hseq).2 f 0 hf_tend
  let term : ℕ → X → ℝ := fun n y ↦ ((n : ℝ) + 1) * max 0 (2 * f n y - 1)
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n ↦
    continuous_const.mul (continuous_const.max ((continuous_const.mul (f n).continuous).sub
      continuous_const))
  have hterm_supp : ∀ n y, y ∉ U n → term n y = 0 := by
    intro n y hyU
    have hfny : f n y = 0 := by
      change ((g n y : unitInterval) : ℝ) = 0
      have hg0 : g n y = 0 := hg_zero n hyU
      simp [hg0]
    simp [term, hfny]
  let S : X → ℝ := fun y ↦ ∑' n : ℕ, term n y
  have hS_cont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hex : ∃ n₀ : ℕ, y ∈ U n₀
    · obtain ⟨n₀, hyU₀⟩ := hex
      have hS_eq : ∀ w ∈ U n₀, S w = term n₀ w := by
        intro w hwU₀
        refine tsum_eq_single n₀ fun n hn ↦ ?_
        have hw_notU : w ∉ U n :=
          Set.disjoint_left.mp (hUdisj hn.symm) hwU₀
        exact hterm_supp n w hw_notU
      exact ((hterm_cont n₀).continuousAt (x := y)).congr
        (Filter.eventually_of_mem ((hUo n₀).mem_nhds hyU₀) fun w hw ↦ (hS_eq w hw).symm)
    · push Not at hex
      have hSy0 : S y = 0 := by
        have hzero : (fun n : ℕ ↦ term n y) = fun _ ↦ (0 : ℝ) :=
          funext fun n ↦ hterm_supp n y (hex n)
        simp [S, hzero]
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hy_eq := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi y)
        (1 / 2) (by norm_num)
      filter_upwards [hy_eq] with w hw
      have hterm_w : ∀ n : ℕ, term n w = 0 := by
        intro n
        have hfny : f n y = 0 := by
          change ((g n y : unitInterval) : ℝ) = 0
          have hg0 : g n y = 0 := hg_zero n (hex n)
          simp [hg0]
        have hdist := hw n
        rw [Real.dist_eq, hfny, zero_sub, abs_neg] at hdist
        have hfnw : f n w < 1 / 2 := lt_of_le_of_lt (le_abs_self _) hdist
        have hmax0 : max (0 : ℝ) (2 * f n w - 1) = 0 := max_eq_left (by linarith)
        simp [term, hmax0]
      have hSw0 : S w = 0 := by
        have hzero : (fun n : ℕ ↦ term n w) = fun _ ↦ (0 : ℝ) := funext hterm_w
        simp [S, hzero]
      rw [hSw0, hSy0, dist_self]
      exact hε
  let SC : C(X, ℝ) := ⟨S, hS_cont⟩
  have hcomp : IsCompact (Set.range SC) :=
    (isPseudocompact_iff_forall_isCompact_range.mp hps) SC
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hSN : S (x N) = (N : ℝ) + 1 := by
    have htermN : term N (x N) = (N : ℝ) + 1 := by
      have hfN : f N (x N) = 1 := by
        change ((g N (x N) : unitInterval) : ℝ) = 1
        rw [hg_one N]
        rfl
      simp [term, hfN]
      norm_num
    have hsingle : S (x N) = term N (x N) := by
      refine tsum_eq_single N fun n hn ↦ ?_
      have hx_notU : x N ∉ U n := Set.disjoint_left.mp (hUdisj hn.symm) (hxU N)
      exact hterm_supp n (x N) hx_notU
    exact hsingle.trans htermN
  have hmemN : SC (x N) ∈ Metric.closedBall (0 : ℝ) M := hM (mem_range_self (x N))
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmemN
  change |S (x N)| ≤ M at hmemN
  rw [hSN, abs_of_pos (by positivity)] at hmemN
  linarith

/-- A Tychonoff pseudocompact Ascoli space is selectively $\omega$-bounded. -/
theorem selectivelyOmegaBoundedSpace_of_isPseudocompact_of_isAscoliSpace {X : Type*}
    [TopologicalSpace X] [T35Space X] (hps : IsPseudocompact X) (hasc : IsAscoliSpace X) :
    SelectivelyOmegaBoundedSpace X :=
  selectivelyOmegaBoundedSpace_of_isPseudocompact_of_isSeqAscoliSpace hps hasc.isSeqAscoliSpace

/-- **Gabriyelyan (2020), Theorem 1.2**: a Tychonoff space is selectively $\omega$-bounded if and
only if it is pseudocompact and sequentially Ascoli. -/
theorem selectivelyOmegaBoundedSpace_iff_isPseudocompact_and_isSeqAscoliSpace {X : Type*}
    [TopologicalSpace X] [T35Space X] :
    SelectivelyOmegaBoundedSpace X ↔ IsPseudocompact X ∧ IsSeqAscoliSpace X :=
  ⟨fun h ↦ ⟨selectivelyOmegaBoundedSpace_to_isPseudocompact h,
      selectivelyOmegaBoundedSpace_to_isSeqAscoliSpace h⟩,
    fun ⟨hps, hseq⟩ ↦ selectivelyOmegaBoundedSpace_of_isPseudocompact_of_isSeqAscoliSpace hps hseq⟩

/-- A Tychonoff space is selectively $\omega$-bounded if and only if it is pseudocompact and
Ascoli. -/
theorem selectivelyOmegaBoundedSpace_iff_isPseudocompact_and_isAscoliSpace {X : Type*}
    [TopologicalSpace X] [T35Space X] :
    SelectivelyOmegaBoundedSpace X ↔ IsPseudocompact X ∧ IsAscoliSpace X :=
  ⟨fun h ↦ ⟨selectivelyOmegaBoundedSpace_to_isPseudocompact h,
      selectivelyOmegaBoundedSpace_to_isAscoliSpace h⟩,
    fun ⟨hps, hasc⟩ ↦ selectivelyOmegaBoundedSpace_of_isPseudocompact_of_isAscoliSpace hps hasc⟩

end PseudocompactnessHierarchy

/-! ### 2. Countable-support $\Sigma$-product in $[0, 1]^\Lambda$ -/

section CountableSupportCube

/-- The $\Sigma$-product $S = \{x \in [0, 1]^\Lambda : \{i \in \Lambda : x_i \neq 0\} \text{ is
countable}\}$ of points in $[0, 1]^\Lambda$ with countable support. -/
def countableSupportCube (Λ : Type*) : Set (Λ → unitInterval) :=
  corsonSigmaProduct (fun _ : Λ ↦ (0 : unitInterval))

lemma countableSupportCube_def (Λ : Type*) :
    countableSupportCube Λ = {x : Λ → unitInterval | {i : Λ | x i ≠ 0}.Countable} :=
  corsonSigmaProduct_def _

@[simp, grind =]
theorem mem_countableSupportCube_iff {Λ : Type*} {x : Λ → unitInterval} :
    x ∈ countableSupportCube Λ ↔ {i : Λ | x i ≠ 0}.Countable :=
  mem_corsonSigmaProduct_iff

theorem zero_mem_countableSupportCube (Λ : Type*) :
    (0 : Λ → unitInterval) ∈ countableSupportCube Λ := by
  simp

theorem dense_countableSupportCube (Λ : Type*) : Dense (countableSupportCube Λ) :=
  dense_corsonSigmaProduct (fun _ : Λ ↦ (0 : unitInterval))

theorem seqCompactSpace_countableSupportCube (Λ : Type*) :
    SeqCompactSpace (countableSupportCube Λ) :=
  seqCompactSpace_corsonSigmaProduct (fun _ : Λ ↦ (0 : unitInterval))

theorem omegaBoundedSpace_countableSupportCube (Λ : Type*) :
    OmegaBoundedSpace (countableSupportCube Λ) := by
  have : OmegaBoundedSpace unitInterval := omegaBoundedSpace_unitInterval
  exact omegaBoundedSpace_corsonSigmaProduct (fun _ : Λ ↦ (0 : unitInterval))

private lemma exists_countable_support_real_eq {Λ : Type*} {f : countableSupportCube Λ → ℝ}
    (hf : Continuous f) :
    ∃ C : Set Λ, C.Countable ∧
      ∀ x y : countableSupportCube Λ, (∀ i ∈ C, x.1 i = y.1 i) → f x = f y := by
  classical
  have : SeqCompactSpace (countableSupportCube Λ) := seqCompactSpace_countableSupportCube Λ
  by_contra hnot
  have hstep_m : ∀ m : ℕ, ∃ C : Set Λ, C.Countable ∧
      ∀ x y : countableSupportCube Λ, (∀ i ∈ C, x.1 i = y.1 i) →
        |f x - f y| < 1 / ((m : ℝ) + 1) := by
    intro m
    by_contra hm
    push Not at hm
    let S := countableSupportCube Λ
    let Step := Σ (C : {C : Set Λ // C.Countable}), S × S
    have h0 : ∃ x y : S, (∀ i ∈ (∅ : Set Λ), x.1 i = y.1 i) ∧
        1 / ((m : ℝ) + 1) ≤ |f x - f y| := hm ∅ countable_empty
    let s0 : Step := ⟨⟨∅, countable_empty⟩, h0.choose, h0.choose_spec.choose⟩
    let next : Step → Step := fun prev ↦
      let C' : Set Λ := prev.1.1 ∪ {i : Λ | prev.2.1.1 i ≠ 0} ∪ {i : Λ | prev.2.2.1 i ≠ 0}
      have hC' : C'.Countable :=
        (prev.1.2.union (mem_countableSupportCube_iff.mp prev.2.1.2)).union
          (mem_countableSupportCube_iff.mp prev.2.2.2)
      let ex := hm C' hC'
      ⟨⟨C', hC'⟩, ex.choose, ex.choose_spec.choose⟩
    let seq : ℕ → Step := Nat.rec s0 fun _ prev ↦ next prev
    have hC_mono : ∀ {j k : ℕ}, j ≤ k → (seq j).1.1 ⊆ (seq k).1.1 := by
      intro j k hjk
      induction k, hjk using Nat.le_induction with
      | base => exact Subset.rfl
      | succ r _ ih =>
        exact ih.trans (subset_union_left.trans subset_union_left)
    have hfar : ∀ k : ℕ, 1 / ((m : ℝ) + 1) ≤ |f (seq k).2.1 - f (seq k).2.2|
      | 0 => h0.choose_spec.choose_spec.2
      | k + 1 => by
        let prev := seq k
        let C' : Set Λ := prev.1.1 ∪ {i : Λ | prev.2.1.1 i ≠ 0} ∪ {i : Λ | prev.2.2.1 i ≠ 0}
        have hC' : C'.Countable :=
          (prev.1.2.union (mem_countableSupportCube_iff.mp prev.2.1.2)).union
            (mem_countableSupportCube_iff.mp prev.2.2.2)
        exact (hm C' hC').choose_spec.choose_spec.2
    have hagree : ∀ (k : ℕ) (i : Λ), i ∈ (seq k).1.1 →
        (seq (k + 1)).2.1.1 i = (seq (k + 1)).2.2.1 i := by
      intro k i hi
      let prev := seq k
      let C' : Set Λ := prev.1.1 ∪ {i : Λ | prev.2.1.1 i ≠ 0} ∪ {i : Λ | prev.2.2.1 i ≠ 0}
      have hC' : C'.Countable :=
        (prev.1.2.union (mem_countableSupportCube_iff.mp prev.2.1.2)).union
          (mem_countableSupportCube_iff.mp prev.2.2.2)
      exact (hm C' hC').choose_spec.choose_spec.1 i (Or.inl (Or.inl hi))
    have hsupp : ∀ (k : ℕ) (i : Λ), i ∉ (seq (k + 1)).1.1 →
        (seq k).2.1.1 i = 0 ∧ (seq k).2.2.1 i = 0 := by
      intro k i hi
      have h1 : i ∉ {j : Λ | (seq k).2.1.1 j ≠ 0} := fun h ↦ hi (Or.inl (Or.inr h))
      have h2 : i ∉ {j : Λ | (seq k).2.2.1 j ≠ 0} := fun h ↦ hi (Or.inr h)
      exact ⟨not_not.mp h1, not_not.mp h2⟩
    have hdiff_fin : ∀ (i : Λ), {k : ℕ | (seq k).2.1.1 i ≠ (seq k).2.2.1 i}.Finite := by
      intro i
      by_cases hex : ∃ j : ℕ, (seq j).2.1.1 i ≠ (seq j).2.2.1 i
      · obtain ⟨j, hj⟩ := hex
        have hij : i ∈ (seq (j + 1)).1.1 := by
          by_contra hnot
          have ⟨hz1, hz2⟩ := hsupp j i hnot
          exact hj (hz1.trans hz2.symm)
        refine (Finset.Iic (j + 1)).finite_toSet.subset fun k hk ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Iic]
        by_contra! hgt
        rcases k with _ | r
        · omega
        · have hir : i ∈ (seq r).1.1 := hC_mono (by omega : j + 1 ≤ r) hij
          exact hk (hagree r i hir)
      · push Not at hex
        have hemp : {k : ℕ | (seq k).2.1.1 i ≠ (seq k).2.2.1 i} = ∅ := by
          ext k; simp [hex k]
        rw [hemp]
        exact Set.finite_empty
    obtain ⟨z, -, φ, hφ, hxlim⟩ :=
      isSeqCompact_univ (fun k : ℕ ↦ mem_univ (seq k).2.1)
    have hylim : Tendsto (fun r : ℕ ↦ (seq (φ r)).2.2) atTop (𝓝 z) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds] at hxlim ⊢
      intro i
      have hfin : {r : ℕ | (seq (φ r)).2.1.1 i ≠ (seq (φ r)).2.2.1 i}.Finite :=
        (hdiff_fin i).preimage hφ.injective.injOn
      have hev : ∀ᶠ r : ℕ in atTop, (seq (φ r)).2.2.1 i = (seq (φ r)).2.1.1 i := by
        by_cases hne : {r : ℕ | (seq (φ r)).2.1.1 i ≠ (seq (φ r)).2.2.1 i}.Nonempty
        · obtain ⟨B, hB⟩ := hfin.bddAbove
          refine eventually_atTop.mpr ⟨B + 1, fun r hr ↦ ?_⟩
          by_contra hdiff
          have hle : r ≤ B := hB (Ne.symm hdiff)
          omega
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine Filter.Eventually.of_forall fun r ↦ ?_
          by_contra hdiff
          have hmem : r ∈ {r : ℕ | (seq (φ r)).2.1.1 i ≠ (seq (φ r)).2.2.1 i} := Ne.symm hdiff
          rw [hne] at hmem
          exact hmem
      exact (hxlim i).congr' (hev.mono fun _ h ↦ h.symm)
    have hfx := hf.continuousAt.tendsto.comp hxlim
    have hfy := hf.continuousAt.tendsto.comp hylim
    have hdiff_lim : Tendsto (fun r : ℕ ↦ f (seq (φ r)).2.1 - f (seq (φ r)).2.2)
        atTop (𝓝 0) := by
      simpa using hfx.sub hfy
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp hdiff_lim (1 / ((m : ℝ) + 1)) hδ
    have hr0 := hr r le_rfl
    rw [Real.dist_eq, sub_zero] at hr0
    linarith [hfar (φ r)]
  choose C hC hC_lt using hstep_m
  refine hnot ⟨⋃ m : ℕ, C m, Set.countable_iUnion hC, fun x y hxy ↦ ?_⟩
  by_contra hne
  have hpos : 0 < |f x - f y| := abs_sub_pos.mpr hne
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / |f x - f y|)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt := hC_lt m x y fun i hi ↦ hxy i (mem_iUnion.mpr ⟨m, hi⟩)
  have h1 : 1 < (m : ℝ) * |f x - f y| := (div_lt_iff₀ hpos).mp hm
  have h2 : |f x - f y| * ((m : ℝ) + 1) < 1 := (lt_div_iff₀ hm_pos).mp hlt
  nlinarith

/-- Every continuous map from `countableSupportCube Λ` to `[0, 1]` extends continuously to
`[0, 1]^Λ` (Glicksberg's theorem for $\Sigma$-products of intervals). -/
theorem countableSupportCube_unitInterval_ext (Λ : Type*)
    (g : countableSupportCube Λ → unitInterval) (hg : Continuous g) :
    ∃ G : (Λ → unitInterval) → unitInterval, Continuous G ∧ G ∘ Subtype.val = g := by
  classical
  obtain ⟨C, hC, hC_eq⟩ := exists_countable_support_real_eq (continuous_subtype_val.comp hg)
  let proj : (Λ → unitInterval) → countableSupportCube Λ := fun z ↦
    ⟨fun i ↦ if i ∈ C then z i else 0, by
      rw [mem_countableSupportCube_iff]
      refine hC.mono fun i hi ↦ ?_
      by_contra hiC
      simp [hiC] at hi⟩
  have hproj_cont : Continuous proj := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    by_cases hiC : i ∈ C
    · have heq : (fun z : Λ → unitInterval ↦ if i ∈ C then z i else 0) = fun z ↦ z i :=
        funext fun z ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hiC)
      rw [heq]
      exact continuous_apply i
    · have heq : (fun z : Λ → unitInterval ↦ if i ∈ C then z i else 0) = fun _ ↦ 0 :=
        funext fun z ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hiC h)
      rw [heq]
      exact continuous_const
  refine ⟨g ∘ proj, hg.comp hproj_cont, funext fun x ↦ ?_⟩
  have hval : ((g (proj x.1) : unitInterval) : ℝ) = ((g x : unitInterval) : ℝ) := by
    refine hC_eq (proj x.1) x fun i hi ↦ ?_
    simp [proj, hi]
  exact Subtype.ext hval

/-- Inclusion of `countableSupportCube Λ` into `[0, 1]^Λ` is a Hausdorff compactification. -/
theorem isHausdorffCompactification_countableSupportCube_val (Λ : Type*) :
    IsHausdorffCompactification (Subtype.val : countableSupportCube Λ → (Λ → unitInterval)) :=
  ⟨inferInstance, inferInstance, (dense_countableSupportCube Λ).isDenseEmbedding_val⟩

/-- Canonical compactification equivalence $\beta S \simeq [0, 1]^\Lambda$ for
$S = \mathrm{countableSupportCube}(\Lambda)$. -/
noncomputable def compactificationEquivStoneCech_countableSupportCube (Λ : Type*) :
    CompactificationEquiv (Subtype.val : countableSupportCube Λ → (Λ → unitInterval))
      (stoneCechUnit : countableSupportCube Λ → StoneCech (countableSupportCube Λ)) :=
  compactificationEquivStoneCechOfUnitIntervalExt
    (isHausdorffCompactification_countableSupportCube_val Λ)
    (countableSupportCube_unitInterval_ext Λ)

/-- The Dieudonné completion of `countableSupportCube Λ` coincides with
$\beta S \simeq [0, 1]^\Lambda$. -/
theorem dieudonneCompletion_countableSupportCube_eq_univ (Λ : Type*) :
    dieudonneCompletion (countableSupportCube Λ) = Set.univ := by
  let S := countableSupportCube Λ
  have : SeqCompactSpace S := seqCompactSpace_countableSupportCube Λ
  have : TotallyCountablyCompactSpace S := SeqCompactSpace.toTotallyCountablyCompactSpace
  have : CountablyCompactSpace S := TotallyCountablyCompactSpace.toCountablyCompactSpace
  have : IsPseudocompact S := CountablyCompactSpace.toIsPseudocompact
  have : T35Space S := IsEmbedding.subtypeVal.t35Space
  have hbnd_univ : IsBoundedSubset (Set.univ : Set S) := fun f ↦ by
    simpa using (isPseudocompact_iff_forall_isCompact_range.mp ‹IsPseudocompact S› f).isBounded
  have hsub := closure_stoneCechUnit_image_subset_dieudonneCompletion hbnd_univ
  rw [Set.image_univ, denseRange_stoneCechUnit.closure_eq] at hsub
  exact Set.eq_univ_of_univ_subset hsub

/-- Any subspace $Y = \mathrm{countableSupportCube}(\Lambda) \cup X \subseteq [0, 1]^\Lambda$ is
an Ascoli space (proved via `t_completion_Ascoli` and $\beta S = \gamma S \simeq [0, 1]^\Lambda$).
-/
theorem isAscoliSpace_countableSupportCube_union {Λ : Type*} (X : Set (Λ → unitInterval)) :
    IsAscoliSpace ↥(countableSupportCube Λ ∪ X) := by
  let S := countableSupportCube Λ
  let Y := S ∪ X
  have : SeqCompactSpace S := seqCompactSpace_countableSupportCube Λ
  have : T35Space S := IsEmbedding.subtypeVal.t35Space
  have hS_asc : IsAscoliSpace S :=
    selectivelyOmegaBoundedSpace_to_isAscoliSpace
      (SeqCompactSpace.toNearSequentiallyCompactSpace.toSelectivelyOmegaBoundedSpace)
  let e := compactificationEquivStoneCech_countableSupportCube Λ
  let Yβ : Set (StoneCech S) := e.toHomeomorph '' Y
  have hSYβ : Set.range (stoneCechUnit : S → StoneCech S) ⊆ Yβ := by
    rintro _ ⟨s, rfl⟩
    refine ⟨s.1, Or.inl s.2, ?_⟩
    exact e.apply_iota s
  have hYβ_asc : IsAscoliSpace Yβ :=
    (t_completion_Ascoli hSYβ).1 hS_asc (by
      rw [dieudonneCompletion_countableSupportCube_eq_univ Λ]
      exact subset_univ Yβ)
  have hY_homeo : Y ≃ₜ Yβ := e.toHomeomorph.image Y
  rw [isAscoliSpace_iff] at hYβ_asc ⊢
  refine ⟨IsEmbedding.subtypeVal.t35Space, fun K hK ↦ ?_⟩
  let post : C(Y, ℝ) → C(Yβ, ℝ) := fun f ↦ f.comp ⟨hY_homeo.symm, hY_homeo.symm.continuous⟩
  have hpost_cont : Continuous post := ContinuousMap.continuous_precomp _
  have hequi := hYβ_asc.2 (post '' K) (hK.image hpost_cont)
  have hrange : (⇑) '' (post '' K) = Set.range (fun g : post '' K ↦ (g.1 : Yβ → ℝ)) := by
    ext h; simp
  rw [hrange] at hequi
  dsimp only [Set.Equicontinuous] at hequi
  rw [← equicontinuous_iff_range] at hequi
  have hrangeK : (⇑) '' K = Set.range (fun f : K ↦ (f.1 : Y → ℝ)) := by
    ext h; simp
  rw [hrangeK]
  dsimp only [Set.Equicontinuous]
  rw [← equicontinuous_iff_range]
  intro y₀
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi (hY_homeo y₀)) ε hε
  filter_upwards [hY_homeo.continuous.continuousAt.preimage_mem_nhds hU] with y hy f
  have hdist := hy ⟨post f.1, ⟨f.1, f.2, rfl⟩⟩
  simpa [post] using hdist

end CountableSupportCube

/-! ### 3. Pseudocompact Ascoli spaces that are not $k_{\mathbb{R}}$-spaces -/

section NonKRPseudocompactAscoli

private lemma isPseudocompact_of_dense_isPseudocompact {Y : Type*} [TopologicalSpace Y]
    {D : Set Y} (hD_dense : Dense D) (hD_ps : IsPseudocompact D) : IsPseudocompact Y := by
  rw [isPseudocompact_iff_forall_isCompact_range] at hD_ps ⊢
  intro f
  let fD : C(D, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : IsCompact (Set.range fD) := hD_ps fD
  have hrange_eq : Set.range fD = f '' D := by
    ext r; simp [fD]
  rw [hrange_eq] at hcomp
  have hsub : Set.range f ⊆ f '' D := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure D := by rw [hD_dense.closure_eq]; exact mem_univ y
    have hfy : f y ∈ closure (f '' D) :=
      image_closure_subset_closure_image f.continuous ⟨y, hy, rfl⟩
    rwa [hcomp.isClosed.closure_eq] at hfy
  have heq : Set.range f = f '' D := Set.Subset.antisymm hsub (image_subset_range f D)
  rwa [heq]

/-- **Proposition (`p:Ascoli-non-kR-pseudocompact`)**. Let $\Lambda$ be a set with
$\aleph_1 < |\Lambda|$, let $X \subseteq [1/2, 1]^\Lambda$, and let
$S = \mathrm{countableSupportCube}(\Lambda)$. Then $Y = S \cup X \subseteq [0, 1]^\Lambda$
satisfies:
(i) $Y$ is a pseudocompact Ascoli space;
(ii) for every compact subset $K \subseteq Y$, $K \cap S$ and $K \cap X$ are compact;
(iii) when $X$ is nonempty, the indicator $\mathbf{1}_X$ is $k$-continuous and discontinuous, so
      $Y$ is not a $k_{\mathbb{R}}$-space;
(iv) $X$ is closed in $Y$. -/
theorem p_Ascoli_non_kR_pseudocompact {Λ : Type u} (hΛ : Cardinal.aleph.{u} 1 < #Λ)
    (X : Set (Λ → unitInterval)) (hX : ∀ x ∈ X, ∀ i : Λ, (1 / 2 : ℝ) ≤ (x i : ℝ)) :
    let Y : Set (Λ → unitInterval) := countableSupportCube Λ ∪ X
    (IsPseudocompact Y ∧ IsAscoliSpace Y) ∧
      (∀ K : Set Y, IsCompact K →
        IsCompact {y : Y | y.1 ∈ countableSupportCube Λ ∧ y ∈ K} ∧
          IsCompact {y : Y | y.1 ∈ X ∧ y ∈ K}) ∧
      (X.Nonempty → ¬ IsKRSpace Y) ∧
      IsClosed {y : Y | y.1 ∈ X} := by
  classical
  intro Y
  let S := countableSupportCube Λ
  have hS_seq : SeqCompactSpace S := seqCompactSpace_countableSupportCube Λ
  have hS_tcc : TotallyCountablyCompactSpace S := SeqCompactSpace.toTotallyCountablyCompactSpace
  have hS_cc : CountablyCompactSpace S := TotallyCountablyCompactSpace.toCountablyCompactSpace
  have hS_ps : IsPseudocompact S := CountablyCompactSpace.toIsPseudocompact
  have hSY_dense : Dense {y : Y | y.1 ∈ S} := by
    rw [dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [mem_univ, iff_true, mem_closure_iff_nhds]
    intro U hU
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
    obtain ⟨V, hVy, hVU⟩ := hU
    obtain ⟨s, hsV, hsS⟩ := mem_closure_iff_nhds.mp
      (by rw [(dense_countableSupportCube Λ).closure_eq]; exact mem_univ y) V hVy
    exact ⟨⟨s, Or.inl hsS⟩, hVU hsV, hsS⟩
  have hS_sub_homeo : {y : Y | y.1 ∈ S} ≃ₜ S :=
    { toFun := fun y ↦ ⟨y.1.1, y.2⟩
      invFun := fun s ↦ ⟨⟨s.1, Or.inl s.2⟩, s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hY_ps : IsPseudocompact Y :=
    isPseudocompact_of_dense_isPseudocompact hSY_dense
      ((Homeomorph.isPseudocompact_iff hS_sub_homeo).mpr hS_ps)
  have hY_asc : IsAscoliSpace Y := isAscoliSpace_countableSupportCube_union X
  have hnot_S_of_half : ∀ z : Λ → unitInterval, (∀ i : Λ, (1 / 2 : ℝ) ≤ (z i : ℝ)) → z ∉ S := by
    intro z hge hzS
    have hall : {i : Λ | z i ≠ 0} = Set.univ := by
      ext i
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h0
      have hi := hge i
      rw [h0] at hi
      norm_num at hi
    rw [mem_countableSupportCube_iff, hall, countable_univ_iff] at hzS
    have hle : #Λ ≤ Cardinal.aleph0.{u} := Cardinal.mk_le_aleph0_iff.mpr hzS
    have hlt : Cardinal.aleph0.{u} < Cardinal.aleph.{u} 1 :=
      Cardinal.aleph0_lt_aleph.mpr zero_lt_one
    exact not_lt_of_ge hle (hlt.trans hΛ)
  have hSX_disj : Disjoint S X :=
    Set.disjoint_left.mpr fun z hzS hzX ↦ hnot_S_of_half z (hX z hzX) hzS
  have hX_closed : IsClosed {y : Y | y.1 ∈ X} := by
    have heq : {y : Y | y.1 ∈ X} = ⋂ i : Λ, {y : Y | (1 / 2 : ℝ) ≤ (y.1 i : ℝ)} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hyX i ↦ hX y.1 hyX i, fun hge ↦ ?_⟩
      rcases y.2 with hyS | hyX
      · exact False.elim (hnot_S_of_half y.1 hge hyS)
      · exact hyX
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  have hK_split : ∀ K : Set Y, IsCompact K →
      IsCompact {y : Y | y.1 ∈ S ∧ y ∈ K} ∧ IsCompact {y : Y | y.1 ∈ X ∧ y ∈ K} := by
    intro K hK
    have hK_closed : IsClosed K := hK.isClosed
    have hG_closed : IsClosed {y : Y | y.1 ∈ X ∧ y ∈ K} := hX_closed.inter hK_closed
    refine ⟨?_, hK.of_isClosed_subset hG_closed (fun _ hy ↦ hy.2)⟩
    let F : Set Y := {y : Y | y.1 ∈ S ∧ y ∈ K}
    have hF_closed : IsClosed F := by
      rw [← closure_eq_iff_isClosed]
      refine Set.Subset.antisymm (fun x hx_cl ↦ ?_) subset_closure
      have hxK : x ∈ K := (closure_minimal (fun (y : Y) (hy : y ∈ F) ↦ hy.2) hK_closed) hx_cl
      by_contra hxF
      have hx_notS : x.1 ∉ S := fun hxS ↦ hxF ⟨hxS, hxK⟩
      have hxX : x.1 ∈ X := by
        rcases x.2 with hxS | hxX
        · exact False.elim (hx_notS hxS)
        · exact hxX
      let Ω₁ := (Cardinal.aleph.{u} 1).ord.ToType
      have hΩ₁_mk : #Ω₁ = Cardinal.aleph.{u} 1 := Cardinal.mk_ord_toType _
      have hle_univ : #Ω₁ ≤ #(Set.univ : Set Λ) := by simpa using hΩ₁_mk.le.trans hΛ.le
      obtain ⟨p, -, hp⟩ := Cardinal.le_mk_iff_exists_subset.mp hle_univ
      let emb : Ω₁ ↪ Λ :=
        (Classical.choice (Cardinal.eq.mp hp.symm)).toEmbedding.trans
          (Function.Embedding.subtype (· ∈ p))
      have hF_seq : IsSeqCompact F := by
        intro u hu
        let uS : ℕ → S := fun n ↦ ⟨(u n).1, (hu n).1⟩
        obtain ⟨s, -, φ, hφ, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (uS n))
        let ys : Y := ⟨s.1, Or.inl s.2⟩
        have hlimY : Tendsto (u ∘ φ) atTop (𝓝 ys) := by
          rw [tendsto_subtype_rng] at hlim ⊢
          exact hlim
        have hysK : ys ∈ K := hK_closed.mem_of_tendsto hlimY
          (Filter.Eventually.of_forall fun k ↦ (hu (φ k)).2)
        exact ⟨ys, ⟨s.2, hysK⟩, φ, hφ, hlimY⟩
      have hq_ex : ∀ α : Ω₁, ∃ q : F, ∀ β : Ω₁, β ≤ α → q.1.1 (emb β) = x.1 (emb β) := by
        intro α
        let Iα := Set.Iic α
        have hIα_count : Countable Iα := by
          rw [← Cardinal.mk_le_aleph0_iff]
          let o : Ordinal.{u} := α.toOrd.1
          have ho_lt : o < (Cardinal.aleph.{u} 1).ord := α.toOrd.2
          have hsucc_lt : Order.succ o < (Cardinal.aleph.{u} 1).ord :=
            (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ho_lt
          have hsucc_card : (Order.succ o).card ≤ Cardinal.aleph0.{u} := by
            have h1 : (Order.succ o).card < Cardinal.aleph.{u} 1 := Cardinal.lt_ord.mp hsucc_lt
            have hsucc : Cardinal.aleph.{u} 1 = Order.succ (Cardinal.aleph0.{u}) := by
              simp
            rw [hsucc, Order.lt_succ_iff] at h1
            exact h1
          have hsub : Set.Iic α ⊆ Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩) := by
            intro β hβ
            have hβ' : β.toOrd ≤ α.toOrd := Ordinal.ToType.mk.symm.le_iff_le.mp hβ
            have hlt' : β.toOrd < ⟨Order.succ o, hsucc_lt⟩ :=
              Subtype.mk_lt_mk.mpr (Order.lt_succ_of_le hβ')
            have hlt'' : Ordinal.ToType.mk β.toOrd <
                Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩ :=
              Ordinal.ToType.mk.lt_iff_lt.mpr hlt'
            simpa [Ordinal.ToType.mk.apply_symm_apply] using hlt''
          let g : ULift.{u + 1, u} (Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) →
              Set.Iio (Order.succ o) :=
            fun z ↦ ⟨z.down.1.toOrd.1, by
              have hz : Ordinal.ToType.mk z.down.1.toOrd <
                  Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩ := by
                simpa [Ordinal.ToType.mk.apply_symm_apply] using z.down.2
              exact Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.lt_iff_lt.mp hz)⟩
          have hinj : Function.Injective g := fun _ _ hab ↦
            ULift.ext (Subtype.ext (Ordinal.ToType.mk.symm.injective
              (Subtype.ext (congrArg (fun z : Set.Iio (Order.succ o) ↦ z.1) hab))))
          have h1 : #(Set.Iic α) ≤ #(Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) :=
            Cardinal.mk_le_mk_of_subset hsub
          have h2 : #(Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) ≤
              (Order.succ o).card := by
            have hlift :
                #(ULift.{u + 1, u} (Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩))) ≤
                  #(Set.Iio (Order.succ o)) := Cardinal.mk_le_of_injective hinj
            rw [Cardinal.mk_uLift, Ordinal.cardinalMk_Iio, Cardinal.lift_le] at hlift
            exact hlift
          exact (h1.trans h2).trans hsucc_card
        let πα : Y → (Iα → unitInterval) := fun y β ↦ y.1 (emb β.1)
        have hπα_cont : Continuous πα :=
          continuous_pi fun β ↦ (continuous_apply (emb β.1)).comp continuous_subtype_val
        have himg_seq : IsSeqCompact (πα '' F) := hF_seq.image hπα_cont.seqContinuous
        have himg_comp : IsCompact (πα '' F) := himg_seq.isCompact
        have hπx : πα x ∈ πα '' F := by
          rw [← himg_comp.isClosed.closure_eq]
          exact image_closure_subset_closure_image hπα_cont ⟨x, hx_cl, rfl⟩
        obtain ⟨yα, hyαF, hyα_eq⟩ := hπx
        refine ⟨⟨yα, hyαF⟩, fun β hβα ↦ ?_⟩
        exact congrFun hyα_eq ⟨β, hβα⟩
      choose q hq using hq_ex
      have hΩ₁_ne : Nonempty Ω₁ := by
        rw [← Cardinal.mk_ne_zero_iff, hΩ₁_mk]
        exact (Cardinal.aleph_pos 1).ne'
      let 𝓕 : Filter Y := Filter.map (fun α : Ω₁ ↦ (q α).1) atTop
      have h𝓕_ne : 𝓕.NeBot := Filter.map_neBot
      have hK𝓕 : K ∈ 𝓕 := Filter.eventually_map.mpr
        (Filter.Eventually.of_forall fun α ↦ (q α).2.2)
      obtain ⟨y, hyK, hy_cl⟩ := hK.exists_clusterPt (Filter.le_principal_iff.mpr hK𝓕)
      have hy_emb : ∀ β : Ω₁, y.1 (emb β) = x.1 (emb β) := by
        intro β
        have heval_cont : Continuous (fun z : Y ↦ z.1 (emb β)) :=
          (continuous_apply (emb β)).comp continuous_subtype_val
        have hmap_cl : ClusterPt (y.1 (emb β))
            (Filter.map (fun α : Ω₁ ↦ (q α).1.1 (emb β)) atTop) :=
          hy_cl.map heval_cont.continuousAt Filter.tendsto_map
        have hev : ∀ᶠ α : Ω₁ in atTop, (q α).1.1 (emb β) = x.1 (emb β) :=
          eventually_atTop.mpr ⟨β, fun α hβα ↦ hq α β hβα⟩
        have hlim_x : Tendsto (fun α : Ω₁ ↦ (q α).1.1 (emb β)) atTop (𝓝 (x.1 (emb β))) :=
          tendsto_nhds_of_eventually_eq hev
        exact eq_of_nhds_neBot (hmap_cl.mono hlim_x)
      have hy_notS : y.1 ∉ S := by
        intro hyS
        have hsub : Set.range emb ⊆ {i : Λ | y.1 i ≠ 0} := by
          rintro _ ⟨β, rfl⟩
          simp only [mem_ofPred_eq]
          rw [hy_emb β]
          intro h0
          have hge := hX x.1 hxX (emb β)
          rw [h0] at hge
          norm_num at hge
        have hle1 : Cardinal.aleph.{u} 1 ≤ #{i : Λ | y.1 i ≠ 0} := by
          rw [← hΩ₁_mk]
          have hinj_emb : Function.Injective (Set.rangeFactorization emb) :=
            Set.rangeFactorization_injective.mpr emb.injective
          exact (Cardinal.mk_le_of_injective hinj_emb).trans
            (Cardinal.mk_le_mk_of_subset hsub)
        have hle0 : #{i : Λ | y.1 i ≠ 0} ≤ Cardinal.aleph0.{u} :=
          Cardinal.mk_le_aleph0_iff.mpr hyS
        have hlt : Cardinal.aleph0.{u} < Cardinal.aleph.{u} 1 :=
          Cardinal.aleph0_lt_aleph.mpr zero_lt_one
        exact not_lt_of_ge (hle1.trans hle0) hlt
      let A : Set Λ := ⋃ α : Ω₁, {i : Λ | (q α).1.1 i ≠ 0}
      have hA_card : #A ≤ Cardinal.aleph.{u} 1 := by
        calc
          #A ≤ #Ω₁ * ⨆ α : Ω₁, #{i : Λ | (q α).1.1 i ≠ 0} :=
            Cardinal.mk_iUnion_le _
          _ ≤ #Ω₁ * Cardinal.aleph0.{u} :=
            mul_le_mul_of_nonneg_left
              (ciSup_le fun α ↦ Cardinal.mk_le_aleph0_iff.mpr (q α).2.1)
              (zero_le : (0 : Cardinal.{u}) ≤ #Ω₁)
          _ = Cardinal.aleph.{u} 1 * Cardinal.aleph0.{u} := by rw [hΩ₁_mk]
          _ = Cardinal.aleph.{u} 1 :=
            Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
              (Cardinal.aleph0_ne_zero)
      have hA_ne_univ : A ≠ Set.univ := by
        intro huniv
        have hle : #Λ ≤ Cardinal.aleph.{u} 1 := by
          have h1 : #(Set.univ : Set Λ) = #Λ := Cardinal.mk_univ
          rw [← huniv] at h1
          exact h1 ▸ hA_card
        exact not_lt_of_ge hle hΛ
      obtain ⟨i₀, hi₀⟩ := Set.ne_univ_iff_exists_notMem A |>.mp hA_ne_univ
      have hy_i₀ : y.1 i₀ = 0 := by
        have heval_cont : Continuous (fun z : Y ↦ z.1 i₀) :=
          (continuous_apply i₀).comp continuous_subtype_val
        have hmap_cl : ClusterPt (y.1 i₀)
            (Filter.map (fun α : Ω₁ ↦ (q α).1.1 i₀) atTop) :=
          hy_cl.map heval_cont.continuousAt Filter.tendsto_map
        have hall0 : ∀ α : Ω₁, (q α).1.1 i₀ = 0 := by
          intro α
          by_contra hne0
          exact hi₀ (mem_iUnion.mpr ⟨α, hne0⟩)
        have hlim0 : Tendsto (fun α : Ω₁ ↦ (q α).1.1 i₀) atTop (𝓝 (0 : unitInterval)) :=
          tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall hall0)
        exact eq_of_nhds_neBot (hmap_cl.mono hlim0)
      have hy_notX : y.1 ∉ X := by
        intro hyX
        have hge := hX y.1 hyX i₀
        rw [hy_i₀] at hge
        norm_num at hge
      rcases y.2 with hyS | hyX
      · exact hy_notS hyS
      · exact hy_notX hyX
    exact hK.of_isClosed_subset hF_closed (fun _ hy ↦ hy.2)
  have hnot_kR : X.Nonempty → ¬ IsKRSpace Y := by
    rintro ⟨x₀, hx₀X⟩ hkR
    let G₀ : Set Y := {y : Y | y.1 ∈ X}
    let ind : Y → ℝ := G₀.indicator 1
    have hind_kcont : IsKContinuous ind := by
      rw [isKContinuous_iff]
      intro K hK
      obtain ⟨hFK, hGK⟩ := hK_split K hK
      let FK : Set Y := {y : Y | y.1 ∈ S ∧ y ∈ K}
      let GK : Set Y := {y : Y | y.1 ∈ X ∧ y ∈ K}
      have hK_eq : K = FK ∪ GK := by
        ext y
        simp only [FK, GK, mem_union, mem_ofPred_eq]
        refine ⟨fun hyK ↦ ?_, fun h ↦ h.elim And.right And.right⟩
        rcases y.2 with hyS | hyX
        · exact Or.inl ⟨hyS, hyK⟩
        · exact Or.inr ⟨hyX, hyK⟩
      rw [hK_eq]
      have hFK_eq : Set.EqOn ind (fun _ ↦ (0 : ℝ)) FK := by
        intro y hy
        have hy_notG : y ∉ G₀ := fun hyX ↦ Set.disjoint_left.mp hSX_disj hy.1 hyX
        exact indicator_of_notMem hy_notG _
      have hGK_eq : Set.EqOn ind (fun _ ↦ (1 : ℝ)) GK := by
        intro y hy
        have hyG : y ∈ G₀ := hy.1
        exact indicator_of_mem hyG _
      exact (continuousOn_const.congr hFK_eq).union_of_isClosed
        (continuousOn_const.congr hGK_eq) hFK.isClosed hGK.isClosed
    have hind_cont : Continuous ind := hkR.continuous_of_isKContinuous hind_kcont
    let y₀ : Y := ⟨x₀, Or.inr hx₀X⟩
    have hy₀G : y₀ ∈ G₀ := hx₀X
    have hy₀1 : ind y₀ = 1 := indicator_of_mem hy₀G _
    let U : Set Y := ind ⁻¹' Set.Ioi (1 / 2 : ℝ)
    have hUo : IsOpen U := isOpen_Ioi.preimage hind_cont
    have hy₀U : y₀ ∈ U := by
      change (1 / 2 : ℝ) < ind y₀
      rw [hy₀1]
      norm_num
    obtain ⟨y, hyU, hyS⟩ := hSY_dense.inter_open_nonempty U hUo ⟨y₀, hy₀U⟩
    have hy_notG : y ∉ G₀ := fun hyX ↦ Set.disjoint_left.mp hSX_disj hyS hyX
    have hy0 : ind y = 0 := indicator_of_notMem hy_notG _
    change (1 / 2 : ℝ) < ind y at hyU
    rw [hy0] at hyU
    norm_num at hyU
  exact ⟨⟨hY_ps, hY_asc⟩, hK_split, hnot_kR, hX_closed⟩

end NonKRPseudocompactAscoli

/-! ### 4. Closed $C^*$-embeddings and weight-preserving closed embeddings -/

section PseudocompactAscoliEmbeddings

private lemma isEmbedding_pi_subtypeVal_unitInterval_local (ι : Type u) :
    IsEmbedding (fun (z : ι → unitInterval) (i : ι) ↦ (z i : ℝ)) where
  toIsInducing := isInducing_iff_nhds.mpr fun z ↦ by
    rw [nhds_pi, nhds_pi]
    change (Filter.pi fun i ↦ 𝓝 (z i)) =
      comap (Pi.map fun _ ↦ Subtype.val) (Filter.pi fun i ↦ 𝓝 ↑(z i))
    rw [← Filter.pi_comap]
    congr 1
    funext i
    exact IsEmbedding.subtypeVal.isInducing.nhds_eq_comap (z i)
  injective _ _ h := funext fun i ↦ Subtype.ext (congrFun h i)

private lemma topologicalWeight_countableSupportCube_union_eq {Λ : Type u}
    (hΛ : Cardinal.aleph.{u} 1 < #Λ) (X : Set (Λ → unitInterval)) :
    topologicalWeight (↥(countableSupportCube Λ ∪ X)) = #Λ := by
  let Y := ↥(countableSupportCube Λ ∪ X)
  have hle : topologicalWeight Y ≤ #Λ := by
    have hemb : IsEmbedding (fun (y : Y) (l : Λ) ↦ (y.1 l : ℝ)) :=
      (isEmbedding_pi_subtypeVal_unitInterval_local Λ).comp IsEmbedding.subtypeVal
    have h1 := (topologicalWeight_le_of_isEmbedding hemb).trans
      (topologicalWeight_pi_real_le_max_aleph0 Λ)
    have hlt0 : Cardinal.aleph0.{u} < #Λ :=
      (Cardinal.aleph0_lt_aleph.mpr zero_lt_one).trans hΛ
    rwa [max_eq_right hlt0.le] at h1
  have hge : #Λ ≤ topologicalWeight Y := by
    classical
    obtain ⟨ℬ, hℬ, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
    let pt : Λ → Y := fun l ↦ ⟨fun j ↦ if j = l then 1 else 0, by
      left
      rw [mem_countableSupportCube_iff]
      refine (Set.finite_singleton l).countable.mono ?_
      intro j hj
      simp only [mem_ofPred_eq, ne_eq] at hj
      simp only [mem_singleton_iff]
      by_contra hjl
      simp [hjl] at hj⟩
    let U : Λ → Set Y := fun l ↦ {y : Y | (1 / 2 : ℝ) < (y.1 l : ℝ)}
    have hUo : ∀ l : Λ, IsOpen (U l) := fun l ↦
      isOpen_lt continuous_const
        (continuous_subtype_val.comp ((continuous_apply l).comp continuous_subtype_val))
    have hptU : ∀ l : Λ, pt l ∈ U l := fun l ↦ by
      change (1 / 2 : ℝ) < ((pt l).1 l : ℝ)
      simp [pt]
      norm_num
    have hex_B : ∀ l : Λ, ∃ B : ↥ℬ, pt l ∈ B.1 ∧ B.1 ⊆ U l := fun l ↦ by
      obtain ⟨B, hB_mem, hptB, hBU⟩ := hℬ.isOpen_iff.mp (hUo l) (pt l) (hptU l)
      exact ⟨⟨B, hB_mem⟩, hptB, hBU⟩
    choose B hB_in hB_sub using hex_B
    have hinj : Function.Injective B := by
      intro l₁ l₂ hB_eq
      by_contra hne
      have hmem : pt l₂ ∈ (B l₁).1 := hB_eq ▸ hB_in l₂
      have hU1 : pt l₂ ∈ U l₁ := hB_sub l₁ hmem
      change (1 / 2 : ℝ) < ((pt l₂).1 l₁ : ℝ) at hU1
      dsimp only [pt] at hU1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hU1
      norm_num at hU1
    rw [← hℬ_card]
    exact Cardinal.mk_le_of_injective hinj
  exact le_antisymm hle hge

private lemma permanence_countableSupportCube_union {X : Type u} [TopologicalSpace X]
    {Λ : Type u} {T₀ : X → (Λ → unitInterval)} (hT₀ : IsEmbedding T₀) :
    let Y : Set (Λ → unitInterval) := countableSupportCube Λ ∪ Set.range T₀
    (OmegaBoundedSpace X → OmegaBoundedSpace Y) ∧
      (SeqCompactSpace X → SeqCompactSpace Y) ∧
      (TotallyCountablyCompactSpace X → TotallyCountablyCompactSpace Y) ∧
      (NearSequentiallyCompactSpace X → NearSequentiallyCompactSpace Y) ∧
      (CountablyCompactSpace X → CountablyCompactSpace Y) := by
  intro Y
  let S := countableSupportCube Λ
  let R := Set.range T₀
  have hS_seq : SeqCompactSpace S := seqCompactSpace_countableSupportCube Λ
  have : OmegaBoundedSpace unitInterval := omegaBoundedSpace_unitInterval
  have hS_ob : OmegaBoundedSpace S :=
    omegaBoundedSpace_corsonSigmaProduct (fun _ : Λ ↦ (0 : unitInterval))
  have hS_tcc : TotallyCountablyCompactSpace S := OmegaBoundedSpace.toTotallyCountablyCompactSpace
  have hR_homeo : X ≃ₜ R := hT₀.toHomeomorph
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hX
    have hR_ob : OmegaBoundedSpace R := (Homeomorph.omegaBoundedSpace_iff hR_homeo).mp hX
    exact OmegaBoundedSpace.union S R
  · intro hX
    have hR_seq : SeqCompactSpace R := ⟨fun u _ ↦ by
      obtain ⟨x, -, φ, hφ, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (hR_homeo.symm (u n)))
      refine ⟨hR_homeo x, mem_univ _, φ, hφ, ?_⟩
      have hcomp : u ∘ φ = hR_homeo ∘ (fun n ↦ hR_homeo.symm (u n)) ∘ φ :=
        funext fun k ↦ by simp
      rw [hcomp]
      exact (hR_homeo.continuous.tendsto x).comp hlim⟩
    exact SeqCompactSpace.union (S := S) (K := R)
  · intro hX
    have hR_tcc : TotallyCountablyCompactSpace R :=
      (Homeomorph.totallyCountablyCompactSpace_iff hR_homeo).mp hX
    exact TotallyCountablyCompactSpace.union S R
  · intro hX
    have hR_nsc : NearSequentiallyCompactSpace R :=
      (Homeomorph.nearSequentiallyCompactSpace_iff hR_homeo).mp hX
    exact NearSequentiallyCompactSpace.union_of_seqCompactSpace (S := S) (K := R) hR_nsc
  · intro hX
    have himg : IsCountablyCompact (hR_homeo '' (Set.univ : Set X)) :=
      (CountablyCompactSpace.isCountablyCompact_univ (E := X)).image hR_homeo.continuous
    rw [Set.image_univ, hR_homeo.surjective.range_eq] at himg
    have hR_cc : CountablyCompactSpace R := isCountablyCompact_univ_iff.mp himg
    exact CountablyCompactSpace.union (S := S) (K := R)

private noncomputable def embedPiToHalfCube {K ι : Type u}
    (e₀ : K → (ι → unitInterval)) :
    K → (ι ⊕ (Cardinal.aleph.{u} 2).out → unitInterval) := fun z l ↦
  match l with
  | Sum.inl i =>
    ⟨(1 + (e₀ z i : ℝ)) / 2, by linarith [(e₀ z i).2.1], by linarith [(e₀ z i).2.2]⟩
  | Sum.inr _ => 1

private lemma isEmbedding_embedPiToHalfCube {K ι : Type u} [TopologicalSpace K]
    {e₀ : K → (ι → unitInterval)} (he₀ : IsEmbedding e₀) :
    IsEmbedding (embedPiToHalfCube e₀) := by
  let I := embedPiToHalfCube e₀
  have hI_cont : Continuous I := by
    refine continuous_pi fun l ↦ ?_
    cases l with
    | inl i =>
      refine Continuous.subtype_mk ?_ _
      exact (continuous_const.add
        (continuous_subtype_val.comp ((continuous_apply i).comp he₀.continuous))).div_const 2
    | inr _ => exact continuous_const
  have hI_inj : Function.Injective I := by
    intro z₁ z₂ h
    apply he₀.injective
    ext i
    have hi := congrArg
      (fun f : ι ⊕ (Cardinal.aleph.{u} 2).out → unitInterval ↦ (f (Sum.inl i) : ℝ)) h
    change (1 + (e₀ z₁ i : ℝ)) / 2 = (1 + (e₀ z₂ i : ℝ)) / 2 at hi
    linarith
  have hI_ind : IsInducing I := by
    let rev : unitInterval → unitInterval := fun u ↦
      ⟨max 0 (min 1 (2 * (u : ℝ) - 1)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    have hrev_cont : Continuous rev :=
      (continuous_const.max (continuous_const.min
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))).subtype_mk _
    let proj : (ι ⊕ (Cardinal.aleph.{u} 2).out → unitInterval) → (ι → unitInterval) :=
      fun f i ↦ rev (f (Sum.inl i))
    have hproj_cont : Continuous proj :=
      continuous_pi fun i ↦ hrev_cont.comp (continuous_apply (Sum.inl i))
    have hcomp : proj ∘ I = e₀ := by
      ext z i
      change max 0 (min 1 (2 * ((1 + (e₀ z i : ℝ)) / 2) - 1)) = (e₀ z i : ℝ)
      have hcalc : 2 * ((1 + (e₀ z i : ℝ)) / 2) - 1 = (e₀ z i : ℝ) := by ring
      rw [hcalc, min_eq_right (e₀ z i).2.2, max_eq_right (e₀ z i).2.1]
    exact (hcomp ▸ he₀.isInducing).of_comp hI_cont hproj_cont
  exact ⟨hI_ind, hI_inj⟩

private lemma embedPiToHalfCube_ge_half {K ι : Type u}
    (e₀ : K → (ι → unitInterval)) (z : K) (l : ι ⊕ (Cardinal.aleph.{u} 2).out) :
    (1 / 2 : ℝ) ≤ (embedPiToHalfCube e₀ z l : ℝ) := by
  cases l with
  | inl i =>
    change (1 / 2 : ℝ) ≤ (1 + (e₀ z i : ℝ)) / 2
    linarith [(e₀ z i).2.1]
  | inr _ =>
    change (1 / 2 : ℝ) ≤ (1 : ℝ)
    norm_num

private lemma embedCompact_to_halfCube {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] :
    ∃ (Λ : Type u) (I : K → (Λ → unitInterval)),
      #Λ = max (topologicalWeight K) (Cardinal.aleph.{u} 2) ∧
      Cardinal.aleph.{u} 1 < #Λ ∧
      IsClosedEmbedding I ∧
      (∀ (z : K) (l : Λ), (1 / 2 : ℝ) ≤ (I z l : ℝ)) := by
  obtain ⟨ι, e₀, hι_card, he₀_emb, _⟩ := exists_isEmbedding_pi_unitInterval_card_le K
  let Λ : Type u := ι ⊕ (Cardinal.aleph.{u} 2).out
  let I := embedPiToHalfCube e₀
  have hI_emb : IsEmbedding I := isEmbedding_embedPiToHalfCube he₀_emb
  have hI_closed : IsClosedEmbedding I :=
    ⟨hI_emb, by rw [← Set.image_univ]; exact (isCompact_univ.image hI_emb.continuous).isClosed⟩
  have hlt12 : Cardinal.aleph.{u} 1 < Cardinal.aleph.{u} 2 :=
    Cardinal.aleph_lt_aleph.mpr one_lt_two
  have h2_inf : Cardinal.aleph0.{u} ≤ Cardinal.aleph.{u} 2 := Cardinal.aleph0_le_aleph 2
  have hmk : #Λ = #ι + Cardinal.aleph.{u} 2 := by simp [Λ, Cardinal.mk_sum, Cardinal.mk_out]
  have hmax1 : #ι + Cardinal.aleph.{u} 2 = max #ι (Cardinal.aleph.{u} 2) := by
    rw [add_comm, Cardinal.add_eq_max h2_inf, max_comm]
  have hΛ_ge2 : Cardinal.aleph.{u} 2 ≤ #Λ := by
    rw [hmk, hmax1]; exact le_max_right _ _
  have hΛ_lt1 : Cardinal.aleph.{u} 1 < #Λ := lt_of_lt_of_le hlt12 hΛ_ge2
  have hK_le_Λ : topologicalWeight K ≤ #Λ := by
    have hembR : IsEmbedding (fun (z : K) (l : Λ) ↦ (I z l : ℝ)) :=
      (isEmbedding_pi_subtypeVal_unitInterval_local Λ).comp hI_emb
    have h1 := (topologicalWeight_le_of_isEmbedding hembR).trans
      (topologicalWeight_pi_real_le_max_aleph0 Λ)
    have h0_le : Cardinal.aleph0.{u} ≤ #Λ := le_trans h2_inf hΛ_ge2
    rwa [max_eq_right h0_le] at h1
  have hΛ_eq : #Λ = max (topologicalWeight K) (Cardinal.aleph.{u} 2) := by
    refine le_antisymm ?_ (max_le hK_le_Λ hΛ_ge2)
    rw [hmk, hmax1]
    exact max_le (hι_card.trans (max_le (h2_inf.trans (le_max_right _ _)) (le_max_left _ _)))
      (le_max_right _ _)
  exact ⟨Λ, I, hΛ_eq, hΛ_lt1, hI_closed, embedPiToHalfCube_ge_half e₀⟩

private lemma isCStarEmbedding_of_stoneCech_subspace {X K : Type u} [TopologicalSpace X]
    [TopologicalSpace K] [T35Space X] [CompactSpace K] [T2Space K]
    {I : StoneCech X → K} (hI : IsClosedEmbedding I) {Y : Set K} {T : X → Y}
    (hT_eq : ∀ x : X, (T x : K) = I (stoneCechUnit x)) :
    IsCStarEmbedding T := by
  rw [isCStarEmbedding_iff]
  refine ⟨?_, fun g hg ↦ ?_⟩
  · have hcomp : (Subtype.val : Y → K) ∘ T = I ∘ stoneCechUnit := funext hT_eq
    rw [← IsEmbedding.subtypeVal.of_comp_iff, hcomp]
    exact hI.isEmbedding.comp isEmbedding_stoneCechUnit
  · obtain ⟨R, hR⟩ := hg.subset_closedBall (0 : ℝ)
    let C : Set ℝ := Metric.closedBall 0 R
    have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
    let gC : X → C := fun x ↦ ⟨g x, hR (mem_range_self x)⟩
    have hgC_cont : Continuous gC := g.continuous.subtype_mk _
    let gβ : C(StoneCech X, ℝ) :=
      ⟨fun z ↦ (stoneCechExtend (β := C) hgC_cont z : ℝ),
       continuous_subtype_val.comp (continuous_stoneCechExtend (β := C) hgC_cont)⟩
    obtain ⟨GK, hGK⟩ := ContinuousMap.exists_extension' hI gβ
    refine ⟨GK.comp ⟨Subtype.val, continuous_subtype_val⟩, fun x ↦ ?_⟩
    change GK (T x : K) = g x
    rw [hT_eq x]
    exact (congrFun hGK (stoneCechUnit x)).trans
      (congrArg Subtype.val (congrFun (stoneCechExtend_extends (β := C) hgC_cont) x))

/-- **Theorem (`t:Tych-embed-ps-Ascoli`)**. Every infinite Tychonoff space $X$ admits a closed
$C^*$-embedding $T : X \to Y$ into a pseudocompact Ascoli space $Y$ that is not a
$k_{\mathbb{R}}$-space, satisfies $w(Y) = \max(w(\beta X), \aleph_2)$, and preserves
$\omega$-boundedness, sequential compactness, total countable compactness, near sequential
compactness, and countable compactness. -/
theorem t_Tych_embed_ps_Ascoli (X : Type u) [TopologicalSpace X] [T35Space X] [Infinite X] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (T : X → Y),
      T35Space Y ∧
      IsCStarEmbedding T ∧
      IsPseudocompact Y ∧
      IsAscoliSpace Y ∧
      ¬ IsKRSpace Y ∧
      topologicalWeight Y = max (topologicalWeight (StoneCech X)) (Cardinal.aleph.{u} 2) ∧
      IsClosed (Set.range T) ∧
      (OmegaBoundedSpace X → OmegaBoundedSpace Y) ∧
      (SeqCompactSpace X → SeqCompactSpace Y) ∧
      (TotallyCountablyCompactSpace X → TotallyCountablyCompactSpace Y) ∧
      (NearSequentiallyCompactSpace X → NearSequentiallyCompactSpace Y) ∧
      (CountablyCompactSpace X → CountablyCompactSpace Y) := by
  obtain ⟨Λ, I, hΛ_eq, hΛ_lt1, hI_closed, hI_half⟩ := embedCompact_to_halfCube (K := StoneCech X)
  let T₀ : X → (Λ → unitInterval) := I ∘ stoneCechUnit
  have hT₀_emb : IsEmbedding T₀ := hI_closed.isEmbedding.comp isEmbedding_stoneCechUnit
  let Y : Set (Λ → unitInterval) := countableSupportCube Λ ∪ Set.range T₀
  let T : X → Y := fun x ↦ ⟨T₀ x, Or.inr ⟨x, rfl⟩⟩
  have hhalf : ∀ z ∈ Set.range T₀, ∀ l : Λ, (1 / 2 : ℝ) ≤ (z l : ℝ) := by
    rintro _ ⟨x, rfl⟩ l
    exact hI_half (stoneCechUnit x) l
  obtain ⟨⟨hY_ps, hY_asc⟩, _, hnot_kR, hX_closed⟩ :=
    p_Ascoli_non_kR_pseudocompact hΛ_lt1 (Set.range T₀) hhalf
  have hrange_eq : Set.range T = {y : Y | y.1 ∈ Set.range T₀} := by
    ext ⟨y, hy⟩
    exact ⟨by rintro ⟨x, h⟩; exact ⟨x, congrArg Subtype.val h⟩, by rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
  obtain ⟨hOB, hSC, hTCC, hNSC, hCC⟩ := permanence_countableSupportCube_union hT₀_emb
  refine ⟨Y, inferInstance, T, inferInstance, ?_, hY_ps, hY_asc, ?_, ?_, ?_,
    hOB, hSC, hTCC, hNSC, hCC⟩
  · exact isCStarEmbedding_of_stoneCech_subspace hI_closed fun _ ↦ rfl
  · exact hnot_kR (Set.range_nonempty T₀)
  · exact (topologicalWeight_countableSupportCube_union_eq hΛ_lt1 (Set.range T₀)).trans hΛ_eq
  · rw [hrange_eq]; exact hX_closed

/-- **Theorem (`t:Tych-embed-ps-Ascoli-2`)**. Every Tychonoff space $X$ admits a closed embedding
$T : X \to Y$ into a pseudocompact Ascoli space $Y$ that is not a $k_{\mathbb{R}}$-space,
satisfies $w(Y) = \max(w(X), \aleph_2)$, and preserves $\omega$-boundedness, sequential
compactness, total countable compactness, near sequential compactness, and countable compactness. -/
theorem t_Tych_embed_ps_Ascoli_2 (X : Type u) [TopologicalSpace X] [T35Space X] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (T : X → Y),
      T35Space Y ∧
      IsClosedEmbedding T ∧
      IsPseudocompact Y ∧
      IsAscoliSpace Y ∧
      ¬ IsKRSpace Y ∧
      topologicalWeight Y = max (topologicalWeight X) (Cardinal.aleph.{u} 2) ∧
      (OmegaBoundedSpace X → OmegaBoundedSpace Y) ∧
      (SeqCompactSpace X → SeqCompactSpace Y) ∧
      (TotallyCountablyCompactSpace X → TotallyCountablyCompactSpace Y) ∧
      (NearSequentiallyCompactSpace X → NearSequentiallyCompactSpace Y) ∧
      (CountablyCompactSpace X → CountablyCompactSpace Y) := by
  by_cases hemp : IsEmpty X
  · let Λ : Type u := (Cardinal.aleph.{u} 2).out
    have hΛ_mk : #Λ = Cardinal.aleph.{u} 2 := Cardinal.mk_out _
    have hΛ_lt1 : Cardinal.aleph.{u} 1 < #Λ := by
      rw [hΛ_mk]; exact Cardinal.aleph_lt_aleph.mpr one_lt_two
    let pt1 : Λ → unitInterval := fun _ ↦ 1
    let X_img : Set (Λ → unitInterval) := {pt1}
    let Y : Set (Λ → unitInterval) := countableSupportCube Λ ∪ X_img
    let T : X → Y := isEmptyElim
    have hhalf : ∀ z ∈ X_img, ∀ l : Λ, (1 / 2 : ℝ) ≤ (z l : ℝ) := by
      rintro z rfl l
      change (1 / 2 : ℝ) ≤ (1 : ℝ)
      norm_num
    obtain ⟨⟨hY_ps, hY_asc⟩, _, hnot_kR, _⟩ :=
      p_Ascoli_non_kR_pseudocompact hΛ_lt1 X_img hhalf
    have hT_closed : IsClosedEmbedding T :=
      ⟨⟨isInducing_iff_nhds.mpr fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩, by
        rw [Set.range_eq_empty]; exact isClosed_empty⟩
    have hwX : topologicalWeight X = 0 := topologicalWeight_of_isEmpty X
    have hwY : topologicalWeight Y = max (topologicalWeight X) (Cardinal.aleph.{u} 2) := by
      rw [topologicalWeight_countableSupportCube_union_eq hΛ_lt1 X_img, hΛ_mk, hwX,
        max_eq_right (zero_le : (0 : Cardinal.{u}) ≤ Cardinal.aleph.{u} 2)]
    have hS_seq : SeqCompactSpace (countableSupportCube Λ) := seqCompactSpace_countableSupportCube Λ
    have hX_seq : SeqCompactSpace X_img := ⟨fun u _ ↦
      ⟨⟨pt1, rfl⟩, mem_univ _, id, strictMono_id,
        tendsto_nhds_of_eventually_eq
          (Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)⟩⟩
    have hY_seq : SeqCompactSpace Y := SeqCompactSpace.union
    have : OmegaBoundedSpace unitInterval := omegaBoundedSpace_unitInterval
    have hY_ob : OmegaBoundedSpace Y :=
      @OmegaBoundedSpace.union _ _ _ (countableSupportCube Λ) X_img
        (omegaBoundedSpace_corsonSigmaProduct (fun _ : Λ ↦ (0 : unitInterval)))
        (CompactSpace.toOmegaBoundedSpace)
    have hY_tcc : TotallyCountablyCompactSpace Y :=
      OmegaBoundedSpace.toTotallyCountablyCompactSpace
    have hY_nsc : NearSequentiallyCompactSpace Y :=
      SeqCompactSpace.toNearSequentiallyCompactSpace
    have hY_cc : CountablyCompactSpace Y :=
      TotallyCountablyCompactSpace.toCountablyCompactSpace
    exact ⟨Y, inferInstance, T, inferInstance, hT_closed, hY_ps, hY_asc,
      hnot_kR (Set.singleton_nonempty pt1), hwY,
      fun _ ↦ hY_ob, fun _ ↦ hY_seq, fun _ ↦ hY_tcc, fun _ ↦ hY_nsc, fun _ ↦ hY_cc⟩
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨K, _, ιK, hιK, hwK_le⟩ := exists_isHausdorffCompactification_topologicalWeight_le X
    obtain ⟨hK_comp, hK_t2, hιK_dense_emb⟩ := hιK
    obtain ⟨Λ, I, hΛ_eq, hΛ_lt1, hI_closed, hI_half⟩ := embedCompact_to_halfCube (K := K)
    let T₀ : X → (Λ → unitInterval) := I ∘ ιK
    have hT₀_emb : IsEmbedding T₀ := hI_closed.isEmbedding.comp hιK_dense_emb.isEmbedding
    let Y : Set (Λ → unitInterval) := countableSupportCube Λ ∪ Set.range T₀
    let T : X → Y := fun x ↦ ⟨T₀ x, Or.inr ⟨x, rfl⟩⟩
    have hhalf : ∀ z ∈ Set.range T₀, ∀ l : Λ, (1 / 2 : ℝ) ≤ (z l : ℝ) := by
      rintro _ ⟨x, rfl⟩ l
      exact hI_half (ιK x) l
    obtain ⟨⟨hY_ps, hY_asc⟩, _, hnot_kR, hX_closed⟩ :=
      p_Ascoli_non_kR_pseudocompact hΛ_lt1 (Set.range T₀) hhalf
    have hT_emb : IsEmbedding T := by
      rw [← IsEmbedding.subtypeVal.of_comp_iff]
      exact hT₀_emb
    have hrange_eq : Set.range T = {y : Y | y.1 ∈ Set.range T₀} := by
      ext ⟨y, hy⟩
      exact ⟨by rintro ⟨x, h⟩; exact ⟨x, congrArg Subtype.val h⟩,
        by rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
    have hT_closed : IsClosedEmbedding T := ⟨hT_emb, by rw [hrange_eq]; exact hX_closed⟩
    have hw_eq : max (topologicalWeight K) (Cardinal.aleph.{u} 2) =
        max (topologicalWeight X) (Cardinal.aleph.{u} 2) := by
      refine le_antisymm ?_ ?_
      · refine max_le ?_ (le_max_right _ _)
        exact hwK_le.trans (max_le ((Cardinal.aleph0_le_aleph 2).trans (le_max_right _ _))
          (le_max_left _ _))
      · exact max_le ((topologicalWeight_le_of_isEmbedding hιK_dense_emb.isEmbedding).trans
          (le_max_left _ _)) (le_max_right _ _)
    obtain ⟨hOB, hSC, hTCC, hNSC, hCC⟩ := permanence_countableSupportCube_union hT₀_emb
    refine ⟨Y, inferInstance, T, inferInstance, hT_closed, hY_ps, hY_asc,
      hnot_kR (Set.range_nonempty T₀), ?_, hOB, hSC, hTCC, hNSC, hCC⟩
    rw [topologicalWeight_countableSupportCube_union_eq hΛ_lt1 (Set.range T₀), hΛ_eq, hw_eq]

end PseudocompactAscoliEmbeddings

end Papers.arxiv_2507_09670
