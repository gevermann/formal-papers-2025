module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import PaperLib.Topology.SelectionPrinciples.SelectiveSeparability
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.InductiveDimension.Classes

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Basic

/-!
# Base Constructions, Clopen Bases on $\mathbb{Q}$, and $I(q, f)$ Sets

Standing definitions and basic lemmas from Sections 2 and 3 of Dow and Pecoraro
(`arXiv:2509.22590`): the enumeration $\{q_n : n \in \omega\}$ of $\mathbb{Q}$, the descending
clopen local base $\{U(q, n) : n \in \omega\}$ for the rational topology $\tau_0$, clopen bases
and countable partition extensions on $\mathbb{Q}$, the sets $I(q, f)$ and $I(q, f, n)$,
sequential closure idempotence $(A^{(1)})^{(1)} = A^{(1)}$ for bases of size $< \mathfrak{b}$,
the dense partition $\{Q_t : t \in 2^{<\omega}\}$ with $\varphi : \mathbb{Q} \to 2^{<\omega}$,
and the mod-finite unbounded family $\{f_\alpha : \alpha < \mathfrak{b}\}$.

## Main declarations

- `Papers.arxiv_2509_22590.enumRat`, `Papers.arxiv_2509_22590.basicNbhd`,
  `Papers.arxiv_2509_22590.tau0`, `Papers.arxiv_2509_22590.IsClopenBasis`,
  `Papers.arxiv_2509_22590.basisTopology`, `Papers.arxiv_2509_22590.extendBasis`.
- `Papers.arxiv_2509_22590.annulus`, `Papers.arxiv_2509_22590.I_slice`,
  `Papers.arxiv_2509_22590.I_set`.
- `Papers.arxiv_2509_22590.AlmostSubset`, `Papers.arxiv_2509_22590.AlmostDisjoint`,
  `Papers.arxiv_2509_22590.AlmostEq`, `Papers.arxiv_2509_22590.SeqConvergesIn`,
  `Papers.arxiv_2509_22590.seqClosureStep`,
  `Papers.arxiv_2509_22590.seqClosureStep_idem_of_card_lt_boundingNumber`.
- `Papers.arxiv_2509_22590.Q_part`, `Papers.arxiv_2509_22590.phiMap`,
  `Papers.arxiv_2509_22590.unboundedFam`.

## Source correspondence

`Hseparable.tex`: standing setup (lines 157–194), Definition 6
(lines 186–194), sequential closure $A^{(1)}$ and idempotence (lines 308–317), dense partition
$\{Q_t : t \in 2^{<\omega}\}$ and unbounded family $\{f_\alpha : \alpha < \mathfrak{b}\}$
(lines 462–469).
-/

public section

open scoped Cardinal Topology Function
open Filter

namespace Papers.arxiv_2509_22590

/-! ### Rational enumeration and standard clopen local base -/

/-- Fixed enumeration $\{q_n : n \in \omega\}$ of $\mathbb{Q}$. -/
def enumRat : ℕ ≃ ℚ :=
  (Denumerable.eqv ℚ).symm

/-- Irrational shrinking radii $r_n = \sqrt{2} / (2(n + 1))$ used to form clopen intervals on
$\mathbb{Q}$. -/
noncomputable def baseRadius (n : ℕ) : ℝ :=
  Real.sqrt 2 / (2 * ((n : ℝ) + 1))

theorem baseRadius_def (n : ℕ) : baseRadius n = Real.sqrt 2 / (2 * ((n : ℝ) + 1)) := by rfl

private lemma baseRadius_pos (n : ℕ) : 0 < baseRadius n := by
  unfold baseRadius
  positivity

private lemma baseRadius_strictAnti : StrictAnti baseRadius := by
  intro m n hmn
  unfold baseRadius
  have h1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have h2 : 2 * ((m : ℝ) + 1) < 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (by omega : 2 * (m + 1) < 2 * (n + 1))
  exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr zero_lt_two) h1 h2

private lemma irrational_baseRadius (n : ℕ) : Irrational (baseRadius n) := by
  unfold baseRadius
  have hq : ((2 * ((n : ℝ) + 1)) : ℝ) = ((2 * (n + 1) : ℚ) : ℝ) := by push_cast; rfl
  rw [hq]
  exact irrational_sqrt_two.div_ratCast (by positivity)

private lemma continuous_ratCast : Continuous ((↑) : ℚ → ℝ) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, by simp [Rat.dist_eq, Real.dist_eq]⟩

/-- Basic clopen neighborhood $U(q, n) = (q - r_n, q + r_n) \cap \mathbb{Q}$ of $q \in \mathbb{Q}$
for $n \in \omega$. -/
def basicNbhd (q : ℚ) (n : ℕ) : Set ℚ :=
  {x : ℚ | (q : ℝ) - baseRadius n < (x : ℝ) ∧ (x : ℝ) < (q : ℝ) + baseRadius n}

theorem mem_basicNbhd_iff {q x : ℚ} {n : ℕ} :
    x ∈ basicNbhd q n ↔ (q : ℝ) - baseRadius n < (x : ℝ) ∧ (x : ℝ) < (q : ℝ) + baseRadius n := by
  constructor <;> intro h <;> exact h

theorem mem_basicNbhd_self (q : ℚ) (n : ℕ) : q ∈ basicNbhd q n := by
  rw [mem_basicNbhd_iff]
  have hr := baseRadius_pos n
  constructor <;> linarith

theorem basicNbhd_anti (q : ℚ) : Antitone (basicNbhd q) := by
  intro m n hmn x hx
  rw [mem_basicNbhd_iff] at hx ⊢
  have hr : baseRadius n ≤ baseRadius m := baseRadius_strictAnti.antitone hmn
  constructor <;> linarith

theorem basicNbhd_strictAnti (q : ℚ) : StrictAnti (basicNbhd q) := by
  intro m n hmn
  refine lt_of_le_of_ne (basicNbhd_anti q hmn.le) fun heq ↦ ?_
  have hr := baseRadius_strictAnti hmn
  obtain ⟨y, hy1, hy2⟩ :=
    exists_rat_btwn (show (q : ℝ) + baseRadius n < (q : ℝ) + baseRadius m by linarith)
  have hy_mem : y ∈ basicNbhd q m := by
    rw [mem_basicNbhd_iff]
    have hpos := baseRadius_pos n
    exact ⟨by linarith, hy2⟩
  have hy_not : y ∉ basicNbhd q n := by
    rw [mem_basicNbhd_iff]
    intro ⟨_, hlt⟩
    linarith
  rw [← heq] at hy_mem
  exact hy_not hy_mem

theorem iInter_basicNbhd (q : ℚ) : (⋂ n : ℕ, basicNbhd q n) = {q} := by
  ext x
  simp only [Set.mem_iInter, mem_basicNbhd_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    have hne_real : (x : ℝ) ≠ (q : ℝ) := Rat.cast_injective.ne hne
    have hdist : 0 < |(x : ℝ) - (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne_real)
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / (2 * |(x : ℝ) - (q : ℝ)|))
    have hxn := hx n
    have hr_lt : baseRadius n < |(x : ℝ) - (q : ℝ)| := by
      unfold baseRadius
      rw [div_lt_iff₀ (by positivity)]
      have hpos1 : 0 < 2 * |(x : ℝ) - (q : ℝ)| := by positivity
      rw [div_lt_iff₀ hpos1] at hn
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    have habs : |(x : ℝ) - (q : ℝ)| < baseRadius n :=
      abs_sub_lt_iff.mpr ⟨by linarith [hxn.2], by linarith [hxn.1]⟩
    linarith
  · rintro rfl n
    exact mem_basicNbhd_iff.mp (mem_basicNbhd_self x n)

theorem isClopen_basicNbhd_std (q : ℚ) (n : ℕ) : IsClopen (basicNbhd q n) := by
  have hopen : IsOpen (basicNbhd q n) := by
    have hsub : basicNbhd q n =
        ((↑) : ℚ → ℝ) ⁻¹' Set.Ioo ((q : ℝ) - baseRadius n) ((q : ℝ) + baseRadius n) := by
      ext x; simp [basicNbhd, Set.mem_Ioo]
    rw [hsub]
    exact isOpen_Ioo.preimage continuous_ratCast
  have hclosed : IsClosed (basicNbhd q n) := by
    have hsub : basicNbhd q n =
        ((↑) : ℚ → ℝ) ⁻¹' Set.Icc ((q : ℝ) - baseRadius n) ((q : ℝ) + baseRadius n) := by
      ext x
      simp only [basicNbhd, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨h1.le, h2.le⟩
      · intro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne h1 fun heq ↦ ?_, lt_of_le_of_ne h2 fun heq ↦ ?_⟩
        · have hirr : Irrational ((q : ℝ) - baseRadius n) :=
            (irrational_baseRadius n).ratCast_sub q
          exact hirr ⟨x, heq.symm⟩
        · have hirr : Irrational ((q : ℝ) + baseRadius n) :=
            (irrational_baseRadius n).ratCast_add q
          exact hirr ⟨x, heq⟩
    rw [hsub]
    exact isClosed_Icc.preimage continuous_ratCast
  exact ⟨hclosed, hopen⟩

/-! ### Clopen bases on $\mathbb{Q}$ and countable partition extensions -/

/-- A family $\tau \subseteq \mathcal{P}(\mathbb{Q})$ is a *clopen basis* on $\mathbb{Q}$ if
$\emptyset, \mathbb{Q} \in \tau$, $\tau$ is closed under binary intersections, and points outside
any $U \in \tau$ are separated from $U$ by a disjoint member of $\tau$. -/
def IsClopenBasis (τ : Set (Set ℚ)) : Prop :=
  ∅ ∈ τ ∧ Set.univ ∈ τ ∧ (∀ U ∈ τ, ∀ V ∈ τ, U ∩ V ∈ τ) ∧
    (∀ U ∈ τ, ∀ x ∉ U, ∃ V ∈ τ, x ∈ V ∧ Disjoint V U)

/-- Topology on $\mathbb{Q}$ generated by a basis $\tau$. -/
abbrev basisTopology (τ : Set (Set ℚ)) : TopologicalSpace ℚ :=
  TopologicalSpace.generateFrom τ

theorem IsClopenBasis.isTopologicalBasis {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ) :
    @TopologicalSpace.IsTopologicalBasis ℚ (basisTopology τ) τ := by
  let _ : TopologicalSpace ℚ := basisTopology τ
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ TopologicalSpace.isOpen_generateFrom_of_mem hU) ?_
  intro x U hxU hU
  induction hU with
  | basic s hs => exact ⟨s, hs, hxU, Set.Subset.rfl⟩
  | univ => exact ⟨Set.univ, hτ.2.1, Set.mem_univ x, Set.Subset.rfl⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨V₁, hV₁, hx₁, hsub₁⟩ := ihs hxU.1
    obtain ⟨V₂, hV₂, hx₂, hsub₂⟩ := iht hxU.2
    exact ⟨V₁ ∩ V₂, hτ.2.2.1 V₁ hV₁ V₂ hV₂, ⟨hx₁, hx₂⟩, Set.inter_subset_inter hsub₁ hsub₂⟩
  | sUnion 𝒮 _ ih =>
    obtain ⟨s, hs𝒮, hxs⟩ := hxU
    obtain ⟨V, hV, hxV, hsub⟩ := ih s hs𝒮 hxs
    exact ⟨V, hV, hxV, hsub.trans (Set.subset_sUnion_of_mem hs𝒮)⟩

theorem IsClopenBasis.isOpen {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ) {U : Set ℚ} (hU : U ∈ τ) :
    @IsOpen ℚ (basisTopology τ) U :=
  let _ : TopologicalSpace ℚ := basisTopology τ
  hτ.isTopologicalBasis.isOpen hU

theorem IsClopenBasis.isClopen {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ) {U : Set ℚ} (hU : U ∈ τ) :
    @IsClopen ℚ (basisTopology τ) U := by
  let _ : TopologicalSpace ℚ := basisTopology τ
  refine ⟨isOpen_compl_iff.mp ?_, hτ.isOpen hU⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, hxV, hdisj⟩ := hτ.2.2.2 U hU x hx
  exact ⟨V, Set.disjoint_left.mp hdisj, hτ.isOpen hV, hxV⟩

theorem IsClopenBasis.zeroDimensionalSpace {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ) :
    @ZeroDimensionalSpace ℚ (basisTopology τ) := by
  let _ : TopologicalSpace ℚ := basisTopology τ
  refine zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mpr fun x ↦
    Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, ⟨hVc, hxV⟩, hVU⟩ ↦
      Filter.mem_of_superset (hVc.isOpen.mem_nhds hxV) hVU⟩
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hV, hxV, hVW⟩ := hτ.isTopologicalBasis.exists_subset_of_mem_open hxW hWo
  exact ⟨V, ⟨hτ.isClopen hV, hxV⟩, hVW.trans hWU⟩

/-- Standard countable clopen basis $\tau_0$ for the rational topology on $\mathbb{Q}$. -/
def tau0 : Set (Set ℚ) :=
  {W : Set ℚ | ∃ S : Finset (ℚ × ℕ), W = ⋂ p ∈ S, basicNbhd p.1 p.2}

theorem basicNbhd_mem_tau0 (q : ℚ) (n : ℕ) : basicNbhd q n ∈ tau0 :=
  ⟨{(q, n)}, by simp⟩

theorem countable_tau0 : tau0.Countable := by
  have hsub : tau0 ⊆ Set.range fun S : Finset (ℚ × ℕ) ↦ ⋂ p ∈ S, basicNbhd p.1 p.2 := by
    rintro W ⟨S, rfl⟩
    exact ⟨S, rfl⟩
  exact (Set.countable_range _).mono hsub

theorem isClopenBasis_tau0 : IsClopenBasis tau0 := by
  refine ⟨⟨{(0, 0), (10, 0)}, ?_⟩, ⟨∅, by simp⟩, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, mem_basicNbhd_iff,
      Set.mem_empty_iff_false, false_iff]
    intro h
    have h0 := h (0, 0) (Or.inl rfl)
    have h1 := h (10, 0) (Or.inr rfl)
    have hr : baseRadius 0 < 2 := by
      unfold baseRadius
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt zero_le_two]
    push_cast at h0 h1
    linarith
  · rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩
    refine ⟨S₁ ∪ S₂, ?_⟩
    ext x
    simp [or_imp, forall_and]
  · rintro _ ⟨S, rfl⟩ x hx
    have hclosed : IsClosed (⋂ p ∈ S, basicNbhd p.1 p.2) :=
      isClosed_biInter fun p _ ↦ (isClopen_basicNbhd_std p.1 p.2).1
    have hopen_compl : IsOpen (⋂ p ∈ S, basicNbhd p.1 p.2)ᶜ := hclosed.isOpen_compl
    rw [Metric.isOpen_iff] at hopen_compl
    obtain ⟨ε, hε, hball⟩ := hopen_compl x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / (2 * ε))
    refine ⟨basicNbhd x n, basicNbhd_mem_tau0 x n, mem_basicNbhd_self x n, ?_⟩
    rw [Set.disjoint_left]
    intro y hy_nbhd hy_inter
    apply hball _ hy_inter
    rw [Metric.mem_ball, Rat.dist_eq, abs_sub_lt_iff]
    rw [mem_basicNbhd_iff] at hy_nbhd
    have hr_lt : baseRadius n < ε := by
      unfold baseRadius
      rw [div_lt_iff₀ (by positivity)]
      have hpos1 : 0 < 2 * ε := by positivity
      rw [div_lt_iff₀ hpos1] at hn
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    constructor <;> linarith [hy_nbhd.1, hy_nbhd.2]

theorem generateFrom_tau0_eq :
    basisTopology tau0 = (inferInstance : TopologicalSpace ℚ) := by
  refine le_antisymm ?_ ?_
  · refine TopologicalSpace.le_def.mpr fun U hU ↦ ?_
    rw [Metric.isOpen_iff] at hU
    let _ : TopologicalSpace ℚ := basisTopology tau0
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hU x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / (2 * ε))
    refine ⟨basicNbhd x n, fun y hy ↦ hball ?_, ?_, mem_basicNbhd_self x n⟩
    · rw [Metric.mem_ball, Rat.dist_eq, abs_sub_lt_iff]
      rw [mem_basicNbhd_iff] at hy
      have hr_lt : baseRadius n < ε := by
        unfold baseRadius
        rw [div_lt_iff₀ (by positivity)]
        have hpos1 : 0 < 2 * ε := by positivity
        rw [div_lt_iff₀ hpos1] at hn
        nlinarith [Real.sqrt_pos.mpr zero_lt_two]
      constructor <;> linarith [hy.1, hy.2]
    · exact isClopenBasis_tau0.isOpen (basicNbhd_mem_tau0 x n)
  · refine TopologicalSpace.le_def.mpr fun U hU ↦ ?_
    induction hU with
    | basic W hW =>
      obtain ⟨S, rfl⟩ := hW
      exact isOpen_biInter_finset fun p _ ↦ (isClopen_basicNbhd_std p.1 p.2).2
    | univ => exact isOpen_univ
    | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
    | sUnion _ _ ih => exact isOpen_sUnion ih

theorem IsClopenBasis.t2Space_of_tau0_subset {τ : Set (Set ℚ)} (_hτ : IsClopenBasis τ)
    (hsub : tau0 ⊆ τ) : @T2Space ℚ (basisTopology τ) := by
  have hle : ∀ U, @IsOpen ℚ (inferInstance : TopologicalSpace ℚ) U →
      @IsOpen ℚ (basisTopology τ) U := by
    intro U hU
    rw [← generateFrom_tau0_eq] at hU
    exact TopologicalSpace.generateFrom_anti hsub U hU
  let t0 : TopologicalSpace ℚ := inferInstance
  let t1 : TopologicalSpace ℚ := basisTopology τ
  refine @T2Space.mk ℚ t1 fun {x y} hxy ↦ ?_
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := @t2_separation ℚ t0 inferInstance x y hxy
  exact ⟨U, V, hle U hU, hle V hV, hxU, hyV, hdisj⟩

/-- Directed unions of clopen bases on $\mathbb{Q}$ are clopen bases. -/
theorem IsClopenBasis.iUnion_chain {ι : Type*} [Nonempty ι] {τ : ι → Set (Set ℚ)}
    (hτ : ∀ i, IsClopenBasis (τ i)) (hdir : Directed (· ⊆ ·) τ) :
    IsClopenBasis (⋃ i, τ i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Set.mem_iUnion.mpr ⟨i₀, (hτ i₀).1⟩, Set.mem_iUnion.mpr ⟨i₀, (hτ i₀).2.1⟩, ?_, ?_⟩
  · intro U hU V hV
    obtain ⟨i, hiU⟩ := Set.mem_iUnion.mp hU
    obtain ⟨j, hjV⟩ := Set.mem_iUnion.mp hV
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact Set.mem_iUnion.mpr ⟨k, (hτ k).2.2.1 U (hik hiU) V (hjk hjV)⟩
  · intro U hU x hx
    obtain ⟨i, hiU⟩ := Set.mem_iUnion.mp hU
    obtain ⟨V, hVi, hxV, hdisj⟩ := (hτ i).2.2.2 U hiU x hx
    exact ⟨V, Set.mem_iUnion.mpr ⟨i, hVi⟩, hxV, hdisj⟩

/-- Extension of a clopen basis $\tau$ by a countable partition $\{U_n : n \in \omega\}$ of
$\mathbb{Q}$. -/
def extendBasis (τ : Set (Set ℚ)) (U : ℕ → Set ℚ) : Set (Set ℚ) :=
  τ ∪ {W : Set ℚ | ∃ V ∈ τ, ∃ n : ℕ, W = V ∩ U n}

@[simp]
theorem mem_extendBasis_iff {τ : Set (Set ℚ)} {U : ℕ → Set ℚ} {W : Set ℚ} :
    W ∈ extendBasis τ U ↔ W ∈ τ ∨ ∃ V ∈ τ, ∃ n : ℕ, W = V ∩ U n :=
  Iff.rfl

theorem IsClopenBasis.extendBasis {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ) {U : ℕ → Set ℚ}
    (hcov : (⋃ n, U n) = Set.univ) (hdisj : Pairwise (Disjoint on U)) :
    IsClopenBasis (extendBasis τ U) := by
  refine ⟨Or.inl hτ.1, Or.inl hτ.2.1, ?_, ?_⟩
  · intro W₁ hW₁ W₂ hW₂
    rcases hW₁ with h1 | ⟨V₁, hV₁, n₁, rfl⟩
    · rcases hW₂ with h2 | ⟨V₂, hV₂, n₂, rfl⟩
      · exact Or.inl (hτ.2.2.1 W₁ h1 W₂ h2)
      · refine Or.inr ⟨W₁ ∩ V₂, hτ.2.2.1 W₁ h1 V₂ hV₂, n₂, ?_⟩
        rw [Set.inter_assoc]
    · rcases hW₂ with h2 | ⟨V₂, hV₂, n₂, rfl⟩
      · refine Or.inr ⟨V₁ ∩ W₂, hτ.2.2.1 V₁ hV₁ W₂ h2, n₁, ?_⟩
        ext x; simp only [Set.mem_inter_iff]; tauto
      · by_cases hnm : n₁ = n₂
        · subst hnm
          refine Or.inr ⟨V₁ ∩ V₂, hτ.2.2.1 V₁ hV₁ V₂ hV₂, n₁, ?_⟩
          ext x; simp only [Set.mem_inter_iff]; tauto
        · have hemp : (V₁ ∩ U n₁) ∩ (V₂ ∩ U n₂) = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, hx1⟩, _, hx2⟩
            exact Set.disjoint_left.mp (hdisj hnm) hx1 hx2
          rw [hemp]
          exact Or.inl hτ.1
  · intro W hW x hx
    rcases hW with hWτ | ⟨V, hV, n, rfl⟩
    · obtain ⟨V', hV', hxV', hdisj'⟩ := hτ.2.2.2 W hWτ x hx
      exact ⟨V', Or.inl hV', hxV', hdisj'⟩
    · by_cases hxV : x ∈ V
      · have hxUn : x ∉ U n := fun hmem ↦ hx ⟨hxV, hmem⟩
        have hxu : x ∈ ⋃ m, U m := by rw [hcov]; exact Set.mem_univ x
        obtain ⟨m, hxUm⟩ := Set.mem_iUnion.mp hxu
        have hmn : m ≠ n := fun heq ↦ hxUn (heq ▸ hxUm)
        refine ⟨Set.univ ∩ U m, Or.inr ⟨Set.univ, hτ.2.1, m, rfl⟩, ⟨Set.mem_univ x, hxUm⟩, ?_⟩
        rw [Set.disjoint_left]
        intro y ⟨_, hyUm⟩ ⟨_, hyUn⟩
        exact Set.disjoint_left.mp (hdisj hmn) hyUm hyUn
      · obtain ⟨V', hV', hxV', hdisj'⟩ := hτ.2.2.2 V hV x hxV
        exact ⟨V', Or.inl hV', hxV', hdisj'.mono_right Set.inter_subset_left⟩

theorem card_extendBasis_lt {τ : Set (Set ℚ)} {U : ℕ → Set ℚ} {κ : Cardinal.{0}}
    (hκ : Cardinal.aleph0 < κ) (hτ : #τ < κ) :
    #(extendBasis τ U) < κ := by
  have hsub : extendBasis τ U ⊆
      τ ∪ Set.range (fun p : τ × ℕ ↦ (p.1 : Set ℚ) ∩ U p.2) := by
    rintro W (hW | ⟨V, hV, n, rfl⟩)
    · exact Or.inl hW
    · exact Or.inr ⟨⟨⟨V, hV⟩, n⟩, rfl⟩
  have h1 : #(extendBasis τ U) ≤ #τ + #(τ × ℕ) :=
    (Cardinal.mk_le_mk_of_subset hsub).trans
      ((Cardinal.mk_union_le _ _).trans (add_le_add_right Cardinal.mk_range_le _))
  calc #(extendBasis τ U) ≤ #τ + #(τ × ℕ) := h1
    _ = #τ + #τ * Cardinal.aleph0 := by
        rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
    _ < κ := Cardinal.add_lt_of_lt hκ.le hτ (Cardinal.mul_lt_of_lt hκ.le hτ hκ)

/-! ### Annuli, $I(q, f)$, almost-containment, and sequential closure -/

/-- The $n$-th annulus $U(q, n) \setminus U(q, n + 1)$ around $q \in \mathbb{Q}$. -/
def annulus (q : ℚ) (n : ℕ) : Set ℚ :=
  basicNbhd q n \ basicNbhd q (n + 1)

@[simp]
theorem mem_annulus_iff {q x : ℚ} {n : ℕ} :
    x ∈ annulus q n ↔ x ∈ basicNbhd q n ∧ x ∉ basicNbhd q (n + 1) :=
  Iff.rfl

/-- The finite slice $I(q, f, n) = \{q_\ell : \ell < f(n)\} \cap (U(q, n) \setminus U(q, n + 1))$.
-/
def I_slice (q : ℚ) (f : ℕ → ℕ) (n : ℕ) : Set ℚ :=
  {x : ℚ | ∃ l < f n, enumRat l = x} ∩ annulus q n

@[simp]
theorem mem_I_slice_iff {q x : ℚ} {f : ℕ → ℕ} {n : ℕ} :
    x ∈ I_slice q f n ↔ (∃ l < f n, enumRat l = x) ∧ x ∈ annulus q n :=
  Iff.rfl

theorem finite_I_slice (q : ℚ) (f : ℕ → ℕ) (n : ℕ) : (I_slice q f n).Finite := by
  have hfin_slice : {x : ℚ | ∃ l < f n, enumRat l = x}.Finite := by
    have : {x : ℚ | ∃ l < f n, enumRat l = x} = enumRat '' (Finset.range (f n) : Set ℕ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    rw [this]
    exact (Finset.finite_toSet _).image enumRat
  exact hfin_slice.inter_of_left _

/-- The canonical converging sequence set $I(q, f) = \bigcup_{n \in \omega} I(q, f, n)$. -/
def I_set (q : ℚ) (f : ℕ → ℕ) : Set ℚ :=
  ⋃ n : ℕ, I_slice q f n

@[simp]
theorem mem_I_set_iff {q x : ℚ} {f : ℕ → ℕ} :
    x ∈ I_set q f ↔ ∃ n : ℕ, x ∈ I_slice q f n :=
  Set.mem_iUnion

theorem I_set_mono {q : ℚ} {f g : ℕ → ℕ} (hfg : f ≤ g) : I_set q f ⊆ I_set q g := by
  intro x hx
  obtain ⟨n, ⟨l, hlf, hql⟩, hann⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n, ⟨l, lt_of_lt_of_le hlf (hfg n), hql⟩, hann⟩

/-- Almost-inclusion $X \subseteq^* Y$, meaning $X \setminus Y$ is finite. -/
def AlmostSubset (X Y : Set ℚ) : Prop :=
  (X \ Y).Finite

@[simp]
theorem almostSubset_iff {X Y : Set ℚ} : AlmostSubset X Y ↔ (X \ Y).Finite :=
  Iff.rfl

/-- Almost-disjointness of subsets $X, Y \subseteq \mathbb{Q}$, meaning $X \cap Y$ is finite. -/
def AlmostDisjoint (X Y : Set ℚ) : Prop :=
  (X ∩ Y).Finite

@[simp]
theorem almostDisjoint_iff {X Y : Set ℚ} : AlmostDisjoint X Y ↔ (X ∩ Y).Finite :=
  Iff.rfl

/-- Equality modulo finite sets $X =^* Y$. -/
def AlmostEq (X Y : Set ℚ) : Prop :=
  AlmostSubset X Y ∧ AlmostSubset Y X

@[simp]
theorem almostEq_iff {X Y : Set ℚ} : AlmostEq X Y ↔ (X \ Y).Finite ∧ (Y \ X).Finite :=
  Iff.rfl

theorem I_set_almostSubset_of_eventually_le {q : ℚ} {f g : ℕ → ℕ}
    (hfg : ∀ᶠ n in atTop, f n ≤ g n) :
    AlmostSubset (I_set q f) (I_set q g) := by
  rw [Filter.eventually_atTop] at hfg
  obtain ⟨N, hN⟩ := hfg
  have hsub : I_set q f \ I_set q g ⊆ ⋃ n ∈ Finset.range N, I_slice q f n := by
    intro x ⟨hx_f, hx_not_g⟩
    obtain ⟨n, ⟨l, hlf, hql⟩, hann⟩ := Set.mem_iUnion.mp hx_f
    by_cases hnN : n < N
    · exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hnN),
        ⟨l, hlf, hql⟩, hann⟩
    · exfalso
      apply hx_not_g
      exact Set.mem_iUnion.mpr ⟨n, ⟨l, lt_of_lt_of_le hlf (hN n (Nat.not_lt.mp hnN)), hql⟩, hann⟩
  exact ((Finset.finite_toSet (Finset.range N)).biUnion fun n _ ↦ finite_I_slice q f n).subset
    hsub

/-- An infinite subset $I \subseteq \mathbb{Q}$ converges to $q \in \mathbb{Q}$ with respect to
the basis $\tau$ if $I \setminus W$ is finite for every $W \in \tau$ with $q \in W$. -/
def SeqConvergesIn (τ : Set (Set ℚ)) (I : Set ℚ) (q : ℚ) : Prop :=
  I.Infinite ∧ ∀ W ∈ τ, q ∈ W → (I \ W).Finite

@[simp]
theorem seqConvergesIn_iff {τ : Set (Set ℚ)} {I : Set ℚ} {q : ℚ} :
    SeqConvergesIn τ I q ↔ I.Infinite ∧ ∀ W ∈ τ, q ∈ W → (I \ W).Finite :=
  Iff.rfl

/-- One-step sequential closure $A^{(1)}$ with respect to $\tau$, consisting of $A$ together with
all limits of $\tau$-converging sequences contained in $A$. -/
def seqClosureStep (τ : Set (Set ℚ)) (A : Set ℚ) : Set ℚ :=
  A ∪ {q : ℚ | ∃ I : Set ℚ, I ⊆ A ∧ SeqConvergesIn τ I q}

@[simp]
theorem mem_seqClosureStep_iff {τ : Set (Set ℚ)} {A : Set ℚ} {q : ℚ} :
    q ∈ seqClosureStep τ A ↔ q ∈ A ∨ ∃ I : Set ℚ, I ⊆ A ∧ SeqConvergesIn τ I q :=
  Iff.rfl

theorem subset_seqClosureStep (τ : Set (Set ℚ)) (A : Set ℚ) :
    A ⊆ seqClosureStep τ A :=
  Set.subset_union_left

/-- If $|\tau| < \mathfrak{b}$, then $(A^{(1)})^{(1)} = A^{(1)}$ for every $A \subseteq \mathbb{Q}$.
-/
theorem seqClosureStep_idem_of_card_lt_boundingNumber {τ : Set (Set ℚ)}
    (hτ : IsClopenBasis τ) (htau0 : tau0 ⊆ τ)
    (hτ_card : #τ < Cardinal.boundingNumber) (A : Set ℚ) :
    seqClosureStep τ (seqClosureStep τ A) = seqClosureStep τ A := by
  classical
  refine le_antisymm ?_ (subset_seqClosureStep τ _)
  rintro q (hq | ⟨I, hIA1, hI_inf, hI_conv⟩)
  · exact hq
  · by_cases hqA : q ∈ A
    · exact Or.inl hqA
    by_cases hIA : (I ∩ A).Infinite
    · refine Or.inr ⟨I ∩ A, Set.inter_subset_right, hIA, fun W hW hqW ↦ ?_⟩
      exact (hI_conv W hW hqW).subset fun x ⟨⟨hxI, _⟩, hxW⟩ ↦ ⟨hxI, hxW⟩
    · have hIA_fin : (I ∩ A).Finite := Set.not_infinite.mp hIA
      have hJ_inf : (I \ A).Infinite := by
        simpa [Set.sdiff_inter_self_eq_sdiff] using hI_inf.sdiff hIA_fin
      have hJ_sub : I \ A ⊆ {x : ℚ | ∃ J : Set ℚ, J ⊆ A ∧ SeqConvergesIn τ J x} := by
        intro x ⟨hxI, hxA⟩
        rcases hIA1 hxI with h | h
        · exact (hxA h).elim
        · exact h
      let emb : ℕ ↪ {x : ℚ // x ∈ I \ A} := hJ_inf.natEmbedding
      let idx : ℕ → ℚ := fun n ↦ (emb n).1
      have hidx_mem : ∀ n, idx n ∈ I \ A := fun n ↦ (emb n).2
      have hexJ : ∀ n, ∃ J : Set ℚ, J ⊆ A ∧ SeqConvergesIn τ J (idx n) :=
        fun n ↦ hJ_sub (hidx_mem n)
      choose J_seq hJA hJ_conv using hexJ
      let 𝒲 := {W : Set ℚ // W ∈ τ ∧ q ∈ W}
      let g_W : 𝒲 → ℕ → ℕ := fun W n ↦
        if h : idx n ∈ W.1 then
          ((((hJ_conv n).2 W.1 W.2.1 h).toFinset.image enumRat.symm).sup id) + 1
        else 0
      have hg_spec : ∀ (W : 𝒲) (n : ℕ) (z : ℚ),
          z ∈ J_seq n → g_W W n ≤ enumRat.symm z → idx n ∈ W.1 → z ∈ W.1 := by
        intro W n z hzJ hge hxnW
        by_contra hzW
        have hfin : (J_seq n \ W.1).Finite := (hJ_conv n).2 W.1 W.2.1 hxnW
        have hlt : enumRat.symm z < g_W W n := by
          simp only [g_W, hxnW, ↓reduceDIte]
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id)
            (Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr ⟨hzJ, hzW⟩, rfl⟩))
        exact not_lt_of_ge hge hlt
      have h𝒲_lt : #𝒲 < Cardinal.lift.{0} Cardinal.boundingNumber := by
        rw [Cardinal.lift_id]
        exact (Cardinal.mk_subtype_le_of_subset fun _ h ↦ h.1).trans_lt hτ_card
      obtain ⟨f, hf⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber g_W h𝒲_lt
      have hex_y : ∀ n : ℕ, ∃ y ∈ J_seq n, f n ≤ enumRat.symm y := by
        intro n
        have hfin_lt : {z : ℚ | enumRat.symm z < f n}.Finite := by
          have : {z : ℚ | enumRat.symm z < f n} = enumRat '' (Finset.range (f n) : Set ℕ) := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
            exact ⟨fun h ↦ ⟨enumRat.symm z, h, enumRat.apply_symm_apply z⟩,
              fun ⟨k, hk, hkz⟩ ↦ by subst hkz; simpa using hk⟩
          rw [this]
          exact (Finset.finite_toSet _).image enumRat
        obtain ⟨y, hyJ, hy_not⟩ := ((hJ_conv n).1.sdiff hfin_lt).nonempty
        exact ⟨y, hyJ, Nat.not_lt.mp hy_not⟩
      choose y hyJ hy_ge using hex_y
      have hy_conv : ∀ W ∈ τ, q ∈ W → ∀ᶠ n in atTop, y n ∈ W := by
        intro W hW hqW
        let w : 𝒲 := ⟨W, hW, hqW⟩
        have hidx_inj : Function.Injective idx := Subtype.val_injective.comp emb.injective
        have hfin_idx : {n : ℕ | idx n ∉ W}.Finite :=
          ((hI_conv W hW hqW).preimage hidx_inj.injOn).subset
            fun n hn ↦ ⟨(hidx_mem n).1, hn⟩
        obtain ⟨N₁, hN₁⟩ := hfin_idx.bddAbove
        have hfw := hf w
        rw [Filter.eventually_atTop] at hfw ⊢
        obtain ⟨N₂, hN₂⟩ := hfw
        refine ⟨max (N₁ + 1) N₂, fun n hn ↦ ?_⟩
        have hxnW : idx n ∈ W := by
          by_contra hnot
          exact not_lt_of_ge (hN₁ hnot) (Nat.lt_of_succ_le ((le_max_left _ _).trans hn))
        exact hg_spec w n (y n) (hyJ n) ((hN₂ n ((le_max_right _ _).trans hn)).trans (hy_ge n))
          hxnW
      have hrange_inf : (Set.range y).Infinite := by
        intro hfin
        have hfin_range : (Set.range y).Finite := hfin
        let _ : Finite (Set.range y) := hfin_range.to_subtype
        obtain ⟨z, hz_inf⟩ := Finite.exists_infinite_fiber
          (fun n ↦ (⟨y n, Set.mem_range_self n⟩ : Set.range y))
        have hzq : z.1 = q := by
          have ht2 : @T2Space ℚ (basisTopology τ) := hτ.t2Space_of_tau0_subset htau0
          by_contra hne
          obtain ⟨U, V, hU, hV, hzU, hqV, hdisj⟩ :=
            @t2_separation ℚ (basisTopology τ) ht2 z.1 q hne
          obtain ⟨W, hWτ, hqW, hWV⟩ :=
            @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
              ℚ (basisTopology τ) τ hτ.isTopologicalBasis q V hqV hV
          have hconv_W := hy_conv W hWτ hqW
          rw [Filter.eventually_atTop] at hconv_W
          obtain ⟨N, hN⟩ := hconv_W
          have hz_inf' : {n : ℕ | y n = z.1}.Infinite := by
            have hpre : (fun n ↦ (⟨y n, Set.mem_range_self n⟩ : Set.range y)) ⁻¹' {z} =
                {n : ℕ | y n = z.1} := by
              ext n; simp [Subtype.ext_iff]
            exact hpre ▸ Set.infinite_coe_iff.mp hz_inf
          obtain ⟨n, hynz, hnN⟩ := (hz_inf'.sdiff (Set.finite_lt_nat N)).nonempty
          have hynW : y n ∈ W := hN n (Nat.not_lt.mp hnN)
          rw [hynz] at hynW
          exact Set.disjoint_left.mp hdisj hzU (hWV hynW)
        have hq_mem : q ∈ A := by
          obtain ⟨n, hn⟩ := hz_inf.nonempty
          have hynz : y n = z.1 := congr_arg Subtype.val hn
          exact hzq ▸ hynz ▸ hJA n (hyJ n)
        exact hqA hq_mem
      refine Or.inr ⟨Set.range y, ?_, hrange_inf, fun W hW hqW ↦ ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hJA n (hyJ n)
      · have hconv_W := hy_conv W hW hqW
        rw [Filter.eventually_atTop] at hconv_W
        obtain ⟨N, hN⟩ := hconv_W
        refine ((Finset.finite_toSet (Finset.range N)).image y).subset ?_
        rintro _ ⟨⟨n, rfl⟩, hyW⟩
        refine Set.mem_image_of_mem y (Finset.mem_coe.mpr (Finset.mem_range.mpr ?_))
        by_contra hge
        exact hyW (hN n (Nat.not_lt.mp hge))

/-! ### Dense partition $\{Q_t : t \in 2^{<\omega}\}$ and unbounded family $\{f_\alpha\}$ -/

private noncomputable def primeIdxOfRat (q : ℚ) : ℕ := by
  classical exact if h : ∃ m : ℕ, Nat.nth Nat.Prime m ∣ q.den then Nat.find h else 0

private def denseRatPart (m : ℕ) : Set ℚ :=
  {q : ℚ | primeIdxOfRat q = m}

private lemma dense_denseRatPart (m : ℕ) :
    @Dense ℚ (basisTopology tau0) (denseRatPart m) := by
  rw [generateFrom_tau0_eq, Metric.dense_iff]
  intro x ε hε
  let p : ℕ := Nat.nth Nat.Prime m
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by positivity) hinv_lt1
  let P : ℕ := p ^ (e + 1)
  have hP_pos : 0 < P := pow_pos hp.pos _
  let k : ℤ := ⌊(x : ℝ) * (P : ℝ)⌋
  let a : ℤ := if (p : ℤ) ∣ k then k + 1 else k
  have ha_ndvd : ¬ ((p : ℤ) ∣ a) := by
    dsimp [a]
    split_ifs with hdvd
    · intro hdvd'
      have h1 : (p : ℤ) ∣ (1 : ℤ) := by
        have := dvd_sub hdvd' hdvd
        simpa using this
      have h2 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
      exact hp.not_dvd_one h2
    · exact hdvd
  have hcop : Nat.Coprime a.natAbs P := by
    refine Nat.Coprime.pow_right (e + 1) ?_
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
    intro hdvd
    exact ha_ndvd (Int.natCast_dvd.mpr hdvd)
  let y : ℚ := Rat.divInt a P
  have hyden : y.den = P := by
    refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp (Rat.den_dvd a P)) ?_
    have hmul : (y : ℚ) * (P : ℚ) = (a : ℚ) := by
      have hydiv : (y : ℚ) = (a : ℚ) / (P : ℚ) := Rat.divInt_eq_div a P
      rw [hydiv, div_mul_cancel₀ _ (by positivity)]
    have hnum : y.num * (P : ℤ) = a * (y.den : ℤ) := by
      have hq : (y.num : ℚ) * (P : ℚ) = (a : ℚ) * (y.den : ℚ) := by
        calc
          (y.num : ℚ) * (P : ℚ) = ((y : ℚ) * (y.den : ℚ)) * (P : ℚ) := by
            rw [Rat.mul_den_eq_num]
          _ = ((y : ℚ) * (P : ℚ)) * (y.den : ℚ) := mul_right_comm _ _ _
          _ = (a : ℚ) * (y.den : ℚ) := by rw [hmul]
      exact_mod_cast hq
    have hdvd_nat : P ∣ a.natAbs * y.den := by
      have habs : (P * y.num.natAbs : ℕ) = a.natAbs * y.den := by
        have := congr_arg Int.natAbs hnum
        simpa [Int.natAbs_mul, mul_comm] using this
      exact ⟨y.num.natAbs, habs.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd_nat
  have hy_part : y ∈ denseRatPart m := by
    simp only [denseRatPart, Set.mem_ofPred_eq, primeIdxOfRat]
    have hex : ∃ j : ℕ, Nat.nth Nat.Prime j ∣ y.den :=
      ⟨m, hyden ▸ dvd_pow_self p (Nat.succ_ne_zero e)⟩
    simp only [hex, ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hex (hyden ▸ dvd_pow_self p (Nat.succ_ne_zero e))) ?_
    by_contra! hlt
    have hdvd_j : Nat.nth Nat.Prime (Nat.find hex) ∣ P := hyden ▸ Nat.find_spec hex
    have hprime_j : (Nat.nth Nat.Prime (Nat.find hex)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hdvd_p : Nat.nth Nat.Prime (Nat.find hex) ∣ p := hprime_j.dvd_of_dvd_pow hdvd_j
    have heq_p : Nat.nth Nat.Prime (Nat.find hex) = p :=
      (Nat.prime_dvd_prime_iff_eq hprime_j hp).mp hdvd_p
    exact hlt.ne ((Nat.nth_injective Nat.infinite_setOfPred_prime) heq_p)
  refine ⟨y, ?_, hy_part⟩
  rw [Metric.mem_ball, Rat.dist_eq]
  have hy_cast : (y : ℝ) = (a : ℝ) / (P : ℝ) :=
    Rat.cast_divInt_of_ne_zero a (by exact_mod_cast hP_pos.ne')
  have hP_real_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ (x : ℝ) * (P : ℝ) := Int.floor_le _
  have hk_gt : (x : ℝ) * (P : ℝ) - 1 < (k : ℝ) := Int.sub_one_lt_floor _
  have ha_bounds : |(a : ℝ) - (x : ℝ) * (P : ℝ)| ≤ 2 := by
    dsimp [a]
    split_ifs
    · push_cast
      rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have hdiv_le : |(y : ℝ) - (x : ℝ)| ≤ 2 / (P : ℝ) := by
    rw [hy_cast, div_sub' hP_real_pos.ne', abs_div, abs_of_pos hP_real_pos, mul_comm (P : ℝ)]
    exact div_le_div_of_nonneg_right ha_bounds hP_real_pos.le
  have hpow_lt : 2 / (P : ℝ) < ε := by
    have hP_eq : (P : ℝ) = (p : ℝ) ^ (e + 1) := by dsimp [P]; push_cast; rfl
    rw [hP_eq, div_eq_mul_inv, ← inv_pow]
    linarith [show (p : ℝ)⁻¹ ^ (e + 1) ≤ (p : ℝ)⁻¹ ^ e from
      pow_le_pow_of_le_one hinv_nonneg hinv_lt1.le (Nat.le_succ e)]
  exact lt_of_le_of_lt hdiv_le hpow_lt

private noncomputable def enumListBool : ℕ ≃ List Bool := by
  classical
  let _ : Encodable (List Bool) := Encodable.ofCountable (List Bool)
  exact (Denumerable.ofEncodableOfInfinite (List Bool)).eqv.symm

/-- Fixed partition $\{Q_t : t \in 2^{<\omega}\}$ of $\mathbb{Q}$ into $\tau_0$-dense sets. -/
noncomputable def Q_part (t : List Bool) : Set ℚ :=
  denseRatPart (enumListBool.symm t)

/-- Index map $\varphi : \mathbb{Q} \to 2^{<\omega}$ defined by $\varphi(q) = t \iff q \in Q_t$. -/
noncomputable def phiMap (q : ℚ) : List Bool :=
  enumListBool (primeIdxOfRat q)

theorem mem_Q_part_iff_phiMap_eq {q : ℚ} {t : List Bool} :
    q ∈ Q_part t ↔ phiMap q = t := by
  simp only [Q_part, denseRatPart, Set.mem_ofPred_eq, phiMap]
  exact eq_comm.trans (enumListBool.symm_apply_eq.trans eq_comm)

theorem phiMap_mem_Q_part (q : ℚ) : q ∈ Q_part (phiMap q) :=
  mem_Q_part_iff_phiMap_eq.mpr rfl

theorem Q_part_pairwise_disjoint : Pairwise (Disjoint on Q_part) := by
  intro s t hst
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro q hqs hqt
  exact hst ((mem_Q_part_iff_phiMap_eq.mp hqs).symm.trans (mem_Q_part_iff_phiMap_eq.mp hqt))

theorem dense_Q_part (t : List Bool) : @Dense ℚ (basisTopology tau0) (Q_part t) :=
  dense_denseRatPart (enumListBool.symm t)

private def strictIncDomSeq (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (f 0 + 1) fun n prev ↦ max (prev + 1) (f (n + 1) + 1)

private lemma lt_strictIncDomSeq (f : ℕ → ℕ) (n : ℕ) : f n < strictIncDomSeq f n := by
  cases n with
  | zero => exact Nat.lt_succ_self (f 0)
  | succ m => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private lemma strictMono_strictIncDomSeq (f : ℕ → ℕ) : StrictMono (strictIncDomSeq f) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma exists_strictMono_unbounded_family :
    ∃ ℬ : Set (ℕ → ℕ), (∀ f ∈ ℬ, StrictMono f) ∧
      ¬ Topology.IsEventuallyBoundedSeq ℬ ∧ #ℬ = Cardinal.boundingNumber := by
  obtain ⟨ℱ, hℱ_unb, hℱ_card⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
  let ℬ : Set (ℕ → ℕ) := strictIncDomSeq '' ℱ
  refine ⟨ℬ, ?_, ?_, ?_⟩
  · rintro _ ⟨f, _, rfl⟩
    exact strictMono_strictIncDomSeq f
  · intro hbdd
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbdd
    refine hℱ_unb (Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, fun f hf ↦ ?_⟩)
    filter_upwards [hg (strictIncDomSeq f) ⟨f, hf, rfl⟩] with n hn
    exact le_trans (lt_strictIncDomSeq f n).le hn
  · refine le_antisymm ?_ (Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq ?_)
    · exact Cardinal.mk_image_le.trans hℱ_card.le
    · intro hbdd
      obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbdd
      refine hℱ_unb (Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, fun f hf ↦ ?_⟩)
      filter_upwards [hg (strictIncDomSeq f) ⟨f, hf, rfl⟩] with n hn
      exact le_trans (lt_strictIncDomSeq f n).le hn

private lemma mk_Iio_boundingNumber_ord :
    #{α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} =
      Cardinal.lift.{1, 0} Cardinal.boundingNumber := by
  change #(Set.Iio Cardinal.boundingNumber.ord) = _
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]

/-- Fixed mod-finite unbounded family $\{f_\alpha : \alpha < \mathfrak{b}\}$ of strictly increasing
functions in $\omega^\omega$. -/
noncomputable def unboundedFam :
    {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} → (ℕ → ℕ) := by
  classical
  let ℬ := Classical.choose exists_strictMono_unbounded_family
  have hℬ_card : #ℬ = Cardinal.boundingNumber :=
    (Classical.choose_spec exists_strictMono_unbounded_family).2.2
  have hcard : #(ULift.{1, 0} ℬ) =
      #{α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} := by
    rw [Cardinal.mk_uLift, hℬ_card, mk_Iio_boundingNumber_ord]
  let e : ℬ ≃ {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} :=
    Equiv.ulift.symm.trans (Classical.choice (Cardinal.eq.mp hcard))
  exact fun α ↦ (e.symm α).1

theorem unboundedFam_strictMono (α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord}) :
    StrictMono (unboundedFam α) := by
  unfold unboundedFam
  exact (Classical.choose_spec exists_strictMono_unbounded_family).1 _ (Subtype.prop _)

theorem not_isEventuallyBounded_unboundedFam (g : ℕ → ℕ) :
    ∃ α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord},
      ∃ᶠ n in atTop, g n < unboundedFam α n := by
  classical
  let ℬ := Classical.choose exists_strictMono_unbounded_family
  have hℬ_unb : ¬ Topology.IsEventuallyBoundedSeq ℬ :=
    (Classical.choose_spec exists_strictMono_unbounded_family).2.1
  have hℬ_card : #ℬ = Cardinal.boundingNumber :=
    (Classical.choose_spec exists_strictMono_unbounded_family).2.2
  have hcard : #(ULift.{1, 0} ℬ) =
      #{α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} := by
    rw [Cardinal.mk_uLift, hℬ_card, mk_Iio_boundingNumber_ord]
  let e : ℬ ≃ {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord} :=
    Equiv.ulift.symm.trans (Classical.choice (Cardinal.eq.mp hcard))
  rw [Topology.not_isEventuallyBoundedSeq_iff] at hℬ_unb
  obtain ⟨f, hfℬ, hfreq⟩ := hℬ_unb g
  refine ⟨e ⟨f, hfℬ⟩, ?_⟩
  have heq : unboundedFam (e ⟨f, hfℬ⟩) = f := by
    unfold unboundedFam
    simp [e]
  rwa [heq]

end Papers.arxiv_2509_22590
