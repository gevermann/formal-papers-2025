module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Bariffi, Antonia Wachter-Zeh, Eitan
   Yaakobi, "Sequence Reconstruction over Coloring Channels for Protein Identification",
   arXiv:2508.02229 (v1), https://arxiv.org/abs/2508.02229v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Order.LiminfLimsup

/-!
# Coloring Channels, Profiles, Information Rate, and Capacity Definitions

Core definitions and elementary bounds for sequence reconstruction over `c`-coloring channels on
the `q`-ary alphabet `Fin q`, following Section II of
Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi,
*Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

## Main declarations

- `Papers.arxiv_2508_02229.colorings`, `Papers.arxiv_2508_02229.card_colorings`:
  the family $\mathcal{I}(q, c)$ of all $c$-element subsets ($c$-colorings) of `Fin q` and its
  cardinality $\binom{q}{c}$.
- `Papers.arxiv_2508_02229.coloredSubseq`,
  `Papers.arxiv_2508_02229.length_coloredSubseq_le`,
  `Papers.arxiv_2508_02229.coloredSubseq_univ`,
  `Papers.arxiv_2508_02229.intro_example_subseq`,
  `Papers.arxiv_2508_02229.example_one_subseq_one`,
  `Papers.arxiv_2508_02229.example_one_subseq_two`: the $I$-colored subsequence
  $\mathbf{y}_I(\mathbf{x})$ obtained by deleting symbols outside $I$, and verification of the
  Section I example and Example 1.
- `Papers.arxiv_2508_02229.IsColoringProfile`,
  `Papers.arxiv_2508_02229.IsDisjointColoringProfile`,
  `Papers.arxiv_2508_02229.isDisjointColoringProfile_of_pairwiseDisjoint`,
  `Papers.arxiv_2508_02229.profileSubseq`, `Papers.arxiv_2508_02229.outputSet`,
  `Papers.arxiv_2508_02229.card_outputSet_le`,
  `Papers.arxiv_2508_02229.card_outputSet_pos`: $c$-coloring profiles of size $t$, pairwise
  disjoint profiles, $\mathbf{I}$-colored output tuples $\mathbf{y}_{\mathbf{I}}(\mathbf{x})$, and
  output sets $\mathcal{S}_q^{(n)}(\mathbf{I})$ of cardinality between $1$ and $q^n$.
- `Papers.arxiv_2508_02229.IsSeqReconstructible`,
  `Papers.arxiv_2508_02229.IsProfileReconstructible`,
  `Papers.arxiv_2508_02229.isProfileReconstructible_iff_card_outputSet_eq`,
  `Papers.arxiv_2508_02229.isProfileReconstructible_of_eq_alphabet`,
  `Papers.arxiv_2508_02229.not_isProfileReconstructible_one`: unique sequence reconstructibility
  and the trivial cases $c = q$ and $c = 1$.
- `Papers.arxiv_2508_02229.infoRate`, `Papers.arxiv_2508_02229.capacity`,
  `Papers.arxiv_2508_02229.infoRate_nonneg_and_le_one`,
  `Papers.arxiv_2508_02229.capacity_nonneg_and_le_one`,
  `Papers.arxiv_2508_02229.isProfileReconstructible_iff_infoRate_eq_one`,
  `Papers.arxiv_2508_02229.capacity_eq_one_of_isProfileReconstructible`: joint channel
  information rate $\mathcal{R}_n(q, c, \mathbf{I})$ and asymptotic capacity
  $\mathcal{C}(q, c, \mathbf{I})$.
- `Papers.arxiv_2508_02229.minReconstructibleProfileSize`,
  `Papers.arxiv_2508_02229.minUniversalProfileSize`,
  `Papers.arxiv_2508_02229.minUniversalProfileSize_eq_sInf_single`,
  `Papers.arxiv_2508_02229.minReconstructibleProfileSize_self`,
  `Papers.arxiv_2508_02229.minUniversalProfileSize_self`: extremal profile sizes
  $t_{\min}(q, c)$ and $T_{\min}(q, c)$ and their trivial values at $c = q$.
- `Papers.arxiv_2508_02229.choose_le_two_pow_binEntropy`,
  `Papers.arxiv_2508_02229.two_pow_binEntropy_div_le_choose`: upper and lower bounds on
  $\binom{n}{k}$ in terms of binary entropy `Real.qaryEntropyBase 2`.

## Source correspondence

- `Sections/Intro.tex`:
  - Section I ternary channel example (`Sections/Intro.tex:8`): `intro_example_subseq`.
- `Sections/problemstatement.tex`:
  - ,  (Eq. (1)):
    `Real.qaryEntropyBase 2`, `choose_le_two_pow_binEntropy`, `two_pow_binEntropy_div_le_choose`.
  - Section II definitions and Example 1 (`Sections/problemstatement.tex:11-37`):
    `colorings`, `card_colorings`, `coloredSubseq`, `length_coloredSubseq_le`, `coloredSubseq_univ`,
    `example_one_subseq_one`, `example_one_subseq_two`, `IsColoringProfile`,
    `IsDisjointColoringProfile`, `isDisjointColoringProfile_of_pairwiseDisjoint`, `profileSubseq`,
    `outputSet`, `card_outputSet_le`, `card_outputSet_pos`, `IsSeqReconstructible`,
    `IsProfileReconstructible`, `isProfileReconstructible_iff_card_outputSet_eq`,
    `isProfileReconstructible_of_eq_alphabet`, `not_isProfileReconstructible_one`.
  -  (Eq. (2)), Problem 2,
    and Problem 3 (`Sections/problemstatement.tex:33-58`):
    `infoRate`, `capacity`, `infoRate_nonneg_and_le_one`, `capacity_nonneg_and_le_one`,
    `isProfileReconstructible_iff_infoRate_eq_one`,
    `capacity_eq_one_of_isProfileReconstructible`, `minReconstructibleProfileSize`,
    `minUniversalProfileSize`, `minUniversalProfileSize_eq_sInf_single`,
    `minReconstructibleProfileSize_self`, `minUniversalProfileSize_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02229

section BinomialEntropyBounds

/-- Upper binomial entropy bound $\binom{n}{k} \le 2^{n \mathrm{H}(k/n)}$ for $k \le n$. -/
theorem choose_le_two_pow_binEntropy {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hkn]
  · have hvol : TauCeti.hammingSphereVolume 2 n k = n.choose k := by
      simp [TauCeti.hammingSphereVolume_def]
    have h := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase
      (q := 2) (n := n) (m := k) le_rfl hn hkn
    simpa [hvol] using h

/-- Lower binomial entropy bound $\frac{1}{n+1} 2^{n \mathrm{H}(k/n)} \le \binom{n}{k}$ for
$k \le n$. -/
theorem two_pow_binEntropy_div_le_choose {n k : ℕ} (hkn : k ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤
      (n.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hkn]
  · have hvol : TauCeti.hammingSphereVolume 2 n k = n.choose k := by
      simp [TauCeti.hammingSphereVolume_def]
    have h := TauCeti.rpow_qaryEntropyBase_div_le_hammingSphereVolume
      (q := 2) (n := n) (m := k) le_rfl hn hkn
    simpa [hvol] using h

end BinomialEntropyBounds

section ColoringChannelDefs

/-- The family $\mathcal{I}(q, c)$ of all $c$-colorings (subsets of cardinality $c$) over the
$q$-ary alphabet $\mathcal{A}_q = \mathrm{Fin}\,q$. -/
def colorings (q c : ℕ) : Finset (Finset (Fin q)) :=
  (Finset.univ : Finset (Fin q)).powersetCard c

/-- Definitional unfolding of `colorings`. -/
lemma colorings_def (q c : ℕ) :
    colorings q c = (Finset.univ : Finset (Fin q)).powersetCard c :=
  rfl

/-- Membership characterization for `colorings q c`. -/
@[simp, grind =]
lemma mem_colorings_iff {q c : ℕ} {I : Finset (Fin q)} :
    I ∈ colorings q c ↔ I.card = c := by
  simp [colorings]

/-- There are $\binom{q}{c}$ distinct $c$-colorings over the $q$-ary alphabet $\mathcal{A}_q$. -/
theorem card_colorings (q c : ℕ) : (colorings q c).card = q.choose c := by
  simp [colorings]

/-- The $I$-colored subsequence $\mathbf{y}_I(\mathbf{x})$ of $\mathbf{x} \in \mathcal{A}_q^n$,
obtained by deleting all entries not belonging to the coloring $I$. -/
def coloredSubseq {q n : ℕ} (I : Finset (Fin q)) (x : Fin n → Fin q) : List (Fin q) :=
  (List.ofFn x).filter (fun a ↦ decide (a ∈ I))

/-- Definitional unfolding of `coloredSubseq`. -/
lemma coloredSubseq_def {q n : ℕ} (I : Finset (Fin q)) (x : Fin n → Fin q) :
    coloredSubseq I x = (List.ofFn x).filter (fun a ↦ decide (a ∈ I)) :=
  rfl

/-- Every symbol appearing in `coloredSubseq I x` belongs to `I`. -/
@[simp, grind =]
lemma mem_coloredSubseq_iff {q n : ℕ} {I : Finset (Fin q)} {x : Fin n → Fin q} {a : Fin q} :
    a ∈ coloredSubseq I x ↔ a ∈ Set.range x ∧ a ∈ I := by
  simp [coloredSubseq, List.mem_filter, List.mem_ofFn]

/-- The $I$-colored subsequence of a length-$n$ word has length at most $n$. -/
theorem length_coloredSubseq_le {q n : ℕ} (I : Finset (Fin q)) (x : Fin n → Fin q) :
    (coloredSubseq I x).length ≤ n := by
  simpa [coloredSubseq] using List.length_filter_le (fun a ↦ decide (a ∈ I)) (List.ofFn x)

/-- When $I = \mathcal{A}_q$, `coloredSubseq Finset.univ x` equals `List.ofFn x`. -/
@[simp]
theorem coloredSubseq_univ {q n : ℕ} (x : Fin n → Fin q) :
    coloredSubseq (Finset.univ : Finset (Fin q)) x = List.ofFn x := by
  simp [coloredSubseq]

/-- Concrete ternary coloring-channel evaluation on `I = {0, 1}` and
`x = ![0, 1, 2, 2, 2, 1, 0, 0, 1]`, yielding `[0, 1, 1, 0, 0, 1]`. -/
theorem intro_example_subseq :
    coloredSubseq ({0, 1} : Finset (Fin 3)) ![0, 1, 2, 2, 2, 1, 0, 0, 1] =
      [0, 1, 1, 0, 0, 1] := by
  decide

/-- Concrete ternary evaluation on `I₁ = {0, 1}` and `x = ![1, 2, 0, 0, 2, 0, 1, 1, 0]`,
yielding `[1, 0, 0, 0, 1, 1, 0]`. -/
theorem example_one_subseq_one :
    coloredSubseq ({0, 1} : Finset (Fin 3)) ![1, 2, 0, 0, 2, 0, 1, 1, 0] =
      [1, 0, 0, 0, 1, 1, 0] := by
  decide

/-- Concrete ternary evaluation on `I₂ = {1, 2}` and `x = ![1, 2, 0, 0, 2, 0, 1, 1, 0]`,
yielding `[1, 2, 2, 1, 1]`. -/
theorem example_one_subseq_two :
    coloredSubseq ({1, 2} : Finset (Fin 3)) ![1, 2, 0, 0, 2, 0, 1, 1, 0] =
      [1, 2, 2, 1, 1] := by
  decide

/-- A $t$-tuple $\mathbf{I} = (I_1, \ldots, I_t)$ of subsets of $\mathcal{A}_q$ is a
*$c$-coloring profile of size $t$* if its entries are pairwise distinct $c$-colorings. -/
def IsColoringProfile {q t : ℕ} (c : ℕ) (I : Fin t → Finset (Fin q)) : Prop :=
  Function.Injective I ∧ ∀ j : Fin t, (I j).card = c

/-- Definitional unfolding of `IsColoringProfile`. -/
lemma isColoringProfile_def {q t : ℕ} (c : ℕ) (I : Fin t → Finset (Fin q)) :
    IsColoringProfile c I ↔ Function.Injective I ∧ ∀ j : Fin t, (I j).card = c :=
  Iff.rfl

/-- Characterization of `IsColoringProfile`. -/
@[simp, grind =]
lemma isColoringProfile_iff {q t : ℕ} {c : ℕ} {I : Fin t → Finset (Fin q)} :
    IsColoringProfile c I ↔ Function.Injective I ∧ ∀ j : Fin t, (I j).card = c :=
  Iff.rfl

/-- A $c$-coloring profile $\mathbf{I}$ is *disjoint* if its colorings $I_1, \ldots, I_t$ are
pairwise disjoint. -/
def IsDisjointColoringProfile {q t : ℕ} (c : ℕ) (I : Fin t → Finset (Fin q)) : Prop :=
  IsColoringProfile c I ∧ Pairwise (Function.onFun Disjoint I)

/-- Definitional unfolding of `IsDisjointColoringProfile`. -/
lemma isDisjointColoringProfile_def {q t : ℕ} (c : ℕ) (I : Fin t → Finset (Fin q)) :
    IsDisjointColoringProfile c I ↔ IsColoringProfile c I ∧ Pairwise (Function.onFun Disjoint I) :=
  Iff.rfl

/-- Characterization of `IsDisjointColoringProfile`. -/
@[simp, grind =]
lemma isDisjointColoringProfile_iff {q t : ℕ} {c : ℕ} {I : Fin t → Finset (Fin q)} :
    IsDisjointColoringProfile c I ↔ IsColoringProfile c I ∧ Pairwise (Function.onFun Disjoint I) :=
  Iff.rfl

/-- A pairwise disjoint family of nonempty `c`-subsets (`1 ≤ c`) is automatically injective,
hence a disjoint `c`-coloring profile. -/
theorem isDisjointColoringProfile_of_pairwiseDisjoint {q t c : ℕ} (hc : 1 ≤ c)
    {I : Fin t → Finset (Fin q)} (hcard : ∀ j : Fin t, (I j).card = c)
    (hdisj : Pairwise (Function.onFun Disjoint I)) :
    IsDisjointColoringProfile c I := by
  refine ⟨⟨fun j₁ j₂ heq ↦ ?_, hcard⟩, hdisj⟩
  by_contra hne
  have hd : Disjoint (I j₁) (I j₂) := hdisj hne
  rw [heq, disjoint_self] at hd
  have h0 : (I j₂).card = 0 := by simp [hd]
  have hc2 := hcard j₂
  omega

/-- The $\mathbf{I}$-colored subsequence tuple
$\mathbf{y}_{\mathbf{I}}(\mathbf{x}) := (\mathbf{y}_{I_1}(\mathbf{x}), \ldots,
\mathbf{y}_{I_t}(\mathbf{x}))$. -/
def profileSubseq {q t n : ℕ} (I : Fin t → Finset (Fin q)) (x : Fin n → Fin q) :
    Fin t → List (Fin q) :=
  fun j ↦ coloredSubseq (I j) x

/-- Definitional unfolding of `profileSubseq`. -/
lemma profileSubseq_def {q t n : ℕ} (I : Fin t → Finset (Fin q)) (x : Fin n → Fin q) :
    profileSubseq I x = fun j ↦ coloredSubseq (I j) x :=
  rfl

/-- Evaluation of `profileSubseq` at coordinate `j`. -/
@[simp, grind =]
lemma profileSubseq_apply {q t n : ℕ} (I : Fin t → Finset (Fin q)) (x : Fin n → Fin q)
    (j : Fin t) :
    profileSubseq I x j = coloredSubseq (I j) x :=
  rfl

/-- The set $\mathcal{S}_q^{(n)}(\mathbf{I}) := \{\mathbf{y}_{\mathbf{I}}(\mathbf{x}) \mid
\mathbf{x} \in \mathcal{A}_q^n\}$ of all $\mathbf{I}$-colored output tuples for length-$n$
inputs. -/
def outputSet (q n : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) :
    Finset (Fin t → List (Fin q)) :=
  Finset.univ.image (profileSubseq (n := n) I)

/-- Definitional unfolding of `outputSet`. -/
lemma outputSet_def (q n : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) :
    outputSet q n I = Finset.univ.image (profileSubseq (n := n) I) :=
  rfl

/-- Membership characterization for `outputSet`. -/
@[simp, grind =]
lemma mem_outputSet_iff {q n t : ℕ} {I : Fin t → Finset (Fin q)}
    {y : Fin t → List (Fin q)} :
    y ∈ outputSet q n I ↔ ∃ x : Fin n → Fin q, profileSubseq I x = y := by
  simp [outputSet]

/-- The output set has cardinality at most $|\mathcal{A}_q^n| = q^n$. -/
theorem card_outputSet_le (q n : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) :
    (outputSet q n I).card ≤ q ^ n := by
  calc (outputSet q n I).card
      ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_image_le
    _ = q ^ n := by simp

/-- Whenever $q \ge 1$, the output set $\mathcal{S}_q^{(n)}(\mathbf{I})$ is nonempty and has
positive cardinality. -/
theorem card_outputSet_pos {q : ℕ} (hq : 1 ≤ q) (n : ℕ) {t : ℕ}
    (I : Fin t → Finset (Fin q)) :
    0 < (outputSet q n I).card := by
  refine Finset.card_pos.mpr ⟨profileSubseq I (fun _ : Fin n ↦ ⟨0, by omega⟩), ?_⟩
  simp

/-- A sequence $\mathbf{x} \in \mathcal{A}_q^n$ is *$\mathbf{I}$-reconstructible* if it is
uniquely determined among all $\mathbf{x}' \in \mathcal{A}_q^n$ by its output tuple
$\mathbf{y}_{\mathbf{I}}(\mathbf{x})$. -/
def IsSeqReconstructible {q t n : ℕ} (I : Fin t → Finset (Fin q))
    (x : Fin n → Fin q) : Prop :=
  ∀ x' : Fin n → Fin q, profileSubseq I x' = profileSubseq I x → x' = x

/-- Definitional unfolding of `IsSeqReconstructible`. -/
lemma isSeqReconstructible_def {q t n : ℕ} (I : Fin t → Finset (Fin q))
    (x : Fin n → Fin q) :
    IsSeqReconstructible I x ↔
      ∀ x' : Fin n → Fin q, profileSubseq I x' = profileSubseq I x → x' = x :=
  Iff.rfl

/-- A coloring profile $\mathbf{I}$ achieves universal sequence reconstruction if every input
sequence $\mathbf{x} \in \mathcal{A}_q^n$ of every length $n \in \mathbb{N}$ is
$\mathbf{I}$-reconstructible. -/
def IsProfileReconstructible {q t : ℕ} (I : Fin t → Finset (Fin q)) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fin q), IsSeqReconstructible I x

/-- Definitional unfolding of `IsProfileReconstructible`. -/
lemma isProfileReconstructible_def {q t : ℕ} (I : Fin t → Finset (Fin q)) :
    IsProfileReconstructible I ↔ ∀ (n : ℕ) (x : Fin n → Fin q), IsSeqReconstructible I x :=
  Iff.rfl

/-- Universal sequence reconstructibility is equivalent to $|\mathcal{S}_q^{(n)}(\mathbf{I})| = q^n$
for all $n \in \mathbb{N}$. -/
theorem isProfileReconstructible_iff_card_outputSet_eq {q t : ℕ}
    (I : Fin t → Finset (Fin q)) :
    IsProfileReconstructible I ↔ ∀ n : ℕ, (outputSet q n I).card = q ^ n := by
  constructor
  · intro h n
    have hinj : Function.Injective (profileSubseq (n := n) I) := fun x₁ x₂ heq ↦ h n x₂ x₁ heq
    rw [outputSet_def, Finset.card_image_of_injective _ hinj]
    simp
  · intro h n x x' heq
    have hinj : Set.InjOn (profileSubseq (n := n) I) (Finset.univ : Finset (Fin n → Fin q)) :=
      Finset.card_image_iff.mp (by simpa [outputSet_def] using h n)
    exact hinj (Finset.mem_univ x') (Finset.mem_univ x) heq

/-- Whenever a profile contains the full alphabet $\mathcal{A}_q$, every input sequence is
$\mathbf{I}$-reconstructible. -/
theorem isProfileReconstructible_of_eq_alphabet {q t : ℕ} (I : Fin t → Finset (Fin q))
    (hfull : ∃ j : Fin t, I j = Finset.univ) :
    IsProfileReconstructible I := by
  obtain ⟨j, hj⟩ := hfull
  intro n x x' heq
  have h1 : List.ofFn x' = List.ofFn x := by
    have := congrFun heq j
    simpa [profileSubseq, hj] using this
  exact List.ofFn_injective h1

/-- When $q \ge 2$, no $1$-coloring profile can reconstruct all sequences over $\mathcal{A}_q$. -/
theorem not_isProfileReconstructible_one {q t : ℕ} (hq : 2 ≤ q)
    {I : Fin t → Finset (Fin q)} (h1 : IsColoringProfile 1 I) :
    ¬ IsProfileReconstructible I := by
  intro hrec
  let x : Fin 2 → Fin q := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  let x' : Fin 2 → Fin q := ![⟨1, by omega⟩, ⟨0, by omega⟩]
  have heq : profileSubseq I x' = profileSubseq I x := by
    ext j
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h1.2 j)
    simp only [profileSubseq_apply, coloredSubseq_def, ha, Finset.mem_singleton, x, x',
      List.ofFn_succ, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, List.ofFn_zero, List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all
  have hxx' := hrec 2 x x' heq
  have h0 := congrFun hxx' 0
  simp [x, x', Fin.ext_iff] at h0

/-- The joint channel information rate
$\mathcal{R}_n(q, c, \mathbf{I}) := \frac{1}{n} \log_q |\mathcal{S}_q^{(n)}(\mathbf{I})|$. -/
noncomputable def infoRate (q n : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) : ℝ :=
  Real.logb (q : ℝ) ((outputSet q n I).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `infoRate`. -/
lemma infoRate_def (q n : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) :
    infoRate q n I = Real.logb (q : ℝ) ((outputSet q n I).card : ℝ) / (n : ℝ) :=
  rfl

/-- The asymptotic capacity
$\mathcal{C}(q, c, \mathbf{I}) := \limsup_{n \to \infty} \mathcal{R}_n(q, c, \mathbf{I})$. -/
noncomputable def capacity (q : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ infoRate q n I) Filter.atTop

/-- Definitional unfolding of `capacity`. -/
lemma capacity_def (q : ℕ) {t : ℕ} (I : Fin t → Finset (Fin q)) :
    capacity q I = Filter.limsup (fun n : ℕ ↦ infoRate q n I) Filter.atTop :=
  rfl

/-- For every $q \ge 2$, $n \ge 1$, and coloring profile $\mathbf{I}$, the information rate
satisfies $0 \le \mathcal{R}_n(q, c, \mathbf{I}) \le 1$. -/
theorem infoRate_nonneg_and_le_one {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) {t : ℕ}
    (I : Fin t → Finset (Fin q)) :
    0 ≤ infoRate q n I ∧ infoRate q n I ≤ 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hpos : (1 : ℝ) ≤ ((outputSet q n I).card : ℝ) := by
    exact_mod_cast card_outputSet_pos (by omega) n I
  have hle : ((outputSet q n I).card : ℝ) ≤ (q : ℝ) ^ (n : ℝ) := by
    have hnat : ((outputSet q n I).card : ℝ) ≤ ((q ^ n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_outputSet_le q n I)
    simpa using hnat
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨div_nonneg (Real.logb_nonneg hq1 hpos) hn0.le, ?_⟩
  rw [infoRate_def, div_le_one hn0]
  calc Real.logb (q : ℝ) ((outputSet q n I).card : ℝ)
      ≤ Real.logb (q : ℝ) ((q : ℝ) ^ (n : ℝ)) :=
        (Real.logb_le_logb hq1 (by linarith) (by linarith)).mpr hle
    _ = (n : ℝ) := Real.logb_rpow (by linarith) (ne_of_gt hq1)

/-- For $q \ge 2$, the capacity satisfies $0 \le \mathcal{C}(q, c, \mathbf{I}) \le 1$. -/
theorem capacity_nonneg_and_le_one {q : ℕ} (hq : 2 ≤ q) {t : ℕ}
    (I : Fin t → Finset (Fin q)) :
    0 ≤ capacity q I ∧ capacity q I ≤ 1 := by
  have hev : ∀ᶠ n in Filter.atTop, infoRate q n I ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact infoRate_nonneg_and_le_one hq hn I
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ infoRate q n I) :=
    ⟨1, hev.mono fun _ h ↦ h.2⟩
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ infoRate q n I) :=
    ⟨0, hev.mono fun _ h ↦ h.1⟩
  refine ⟨?_, ?_⟩
  · exact Filter.le_limsup_of_frequently_le (hev.frequently.mono fun _ h ↦ h.1) hbdd_above
  · exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le (hev.mono fun _ h ↦ h.2)

/-- Maximum information rate $\mathcal{R}_n(q, c, \mathbf{I}) = 1$ for all $n \ge 1$ is equivalent
to universal reconstructibility of $\mathbf{I}$ when $q \ge 2$. -/
theorem isProfileReconstructible_iff_infoRate_eq_one {q : ℕ} (hq : 2 ≤ q) {t : ℕ}
    (I : Fin t → Finset (Fin q)) :
    IsProfileReconstructible I ↔ ∀ n : ℕ, 1 ≤ n → infoRate q n I = 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  rw [isProfileReconstructible_iff_card_outputSet_eq]
  constructor
  · intro h n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [infoRate_def, h n, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq1,
      mul_one, div_self hn0]
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hle := card_outputSet_le q 0 I
      have hpos := card_outputSet_pos (by omega) 0 I
      simp only [pow_zero] at hle ⊢
      omega
    · have hr := h n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [infoRate_def, div_eq_one_iff_eq hn0] at hr
      have hcard_pos : (0 : ℝ) < ((outputSet q n I).card : ℝ) :=
        Nat.cast_pos.mpr (card_outputSet_pos (by omega) n I)
      have hpow : ((outputSet q n I).card : ℝ) = (q : ℝ) ^ (n : ℝ) := by
        calc ((outputSet q n I).card : ℝ)
            = (q : ℝ) ^ Real.logb (q : ℝ) ((outputSet q n I).card : ℝ) :=
              (Real.rpow_logb (by linarith) (ne_of_gt hq1) hcard_pos).symm
          _ = (q : ℝ) ^ (n : ℝ) := by rw [hr]
      have hpow_nat : ((outputSet q n I).card : ℝ) = ((q ^ n : ℕ) : ℝ) := by
        simpa using hpow
      exact Nat.cast_injective hpow_nat

/-- If $q \ge 2$ and $\mathbf{I}$ achieves universal sequence reconstruction (equivalently,
maximum information rate), then its asymptotic capacity is $\mathcal{C}(q, c, \mathbf{I}) = 1$. -/
theorem capacity_eq_one_of_isProfileReconstructible {q : ℕ} (hq : 2 ≤ q) {t : ℕ}
    {I : Fin t → Finset (Fin q)} (hrec : IsProfileReconstructible I) :
    capacity q I = 1 := by
  have hev : ∀ᶠ n in Filter.atTop, infoRate q n I = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (isProfileReconstructible_iff_infoRate_eq_one hq I).mp hrec n hn
  have htend : Filter.Tendsto (fun n : ℕ ↦ infoRate q n I) Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact htend.limsup_eq

/-- The smallest size $t_{\min}(q, c)$ for which there exists a $c$-coloring profile of size $t$
over $\mathcal{A}_q$ achieving universal reconstructibility (`0` when no such profile exists). -/
noncomputable def minReconstructibleProfileSize (q c : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ I : Fin t → Finset (Fin q),
    IsColoringProfile c I ∧ IsProfileReconstructible I}

/-- Definitional unfolding of `minReconstructibleProfileSize`. -/
theorem minReconstructibleProfileSize_def (q c : ℕ) :
    minReconstructibleProfileSize q c =
      sInf {t : ℕ | ∃ I : Fin t → Finset (Fin q),
        IsColoringProfile c I ∧ IsProfileReconstructible I} :=
  rfl

/-- The smallest size $T_{\min}(q, c)$ such that every $c$-coloring profile of size $t \ge
T_{\min}(q, c)$ over $\mathcal{A}_q$ achieves universal reconstructibility. -/
noncomputable def minUniversalProfileSize (q c : ℕ) : ℕ :=
  sInf {T : ℕ | ∀ (t : ℕ), T ≤ t → ∀ I : Fin t → Finset (Fin q),
    IsColoringProfile c I → IsProfileReconstructible I}

/-- Definitional unfolding of `minUniversalProfileSize`. -/
theorem minUniversalProfileSize_def (q c : ℕ) :
    minUniversalProfileSize q c =
      sInf {T : ℕ | ∀ (t : ℕ), T ≤ t → ∀ I : Fin t → Finset (Fin q),
        IsColoringProfile c I → IsProfileReconstructible I} :=
  rfl

/-- For `minUniversalProfileSize`, requiring universal reconstructibility for every size `t ≥ T`
is equivalent to requiring it at the single size `T`. -/
theorem minUniversalProfileSize_eq_sInf_single (q c : ℕ) :
    minUniversalProfileSize q c =
      sInf {T : ℕ | ∀ I : Fin T → Finset (Fin q),
        IsColoringProfile c I → IsProfileReconstructible I} := by
  rw [minUniversalProfileSize_def]
  congr 1
  ext T
  constructor
  · intro h I hI
    exact h T le_rfl I hI
  · intro h t ht I hI
    let I' : Fin T → Finset (Fin q) := fun j ↦ I (Fin.castLE ht j)
    have hI' : IsColoringProfile c I' := by
      refine ⟨fun j₁ j₂ heq ↦ ?_, fun j ↦ hI.2 _⟩
      exact Fin.castLE_injective ht (hI.1 heq)
    have hrec' := h I' hI'
    intro n x x' heq
    refine hrec' n x x' ?_
    funext j
    exact congrFun heq (Fin.castLE ht j)

/-- For $q \ge 2$, the trivial $q$-coloring profile $(\mathcal{A}_q)$ of size $1$ achieves
reconstructibility, so $t_{\min}(q, q) = 1$. -/
theorem minReconstructibleProfileSize_self {q : ℕ} (hq : 2 ≤ q) :
    minReconstructibleProfileSize q q = 1 := by
  have h1 : 1 ∈ {t : ℕ | ∃ I : Fin t → Finset (Fin q),
      IsColoringProfile q I ∧ IsProfileReconstructible I} := by
    refine ⟨fun _ ↦ Finset.univ, ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ by simp⟩, ?_⟩
    exact isProfileReconstructible_of_eq_alphabet _ ⟨0, rfl⟩
  have h0 : 0 ∉ {t : ℕ | ∃ I : Fin t → Finset (Fin q),
      IsColoringProfile q I ∧ IsProfileReconstructible I} := by
    rintro ⟨I, _, hrec⟩
    have hcard := (isProfileReconstructible_iff_card_outputSet_eq I).mp hrec 1
    have hout : (outputSet q 1 I).card ≤ 1 := by
      have hsub : outputSet q 1 I ⊆ {fun i : Fin 0 ↦ Fin.elim0 i} := by
        intro y _
        simp only [Finset.mem_singleton]
        ext i
        exact Fin.elim0 i
      exact (Finset.card_le_card hsub).trans (by simp)
    simp only [pow_one] at hcard
    omega
  have hle : minReconstructibleProfileSize q q ≤ 1 := Nat.sInf_le h1
  have hne : minReconstructibleProfileSize q q ≠ 0 := by
    intro hz
    have hmem := Nat.sInf_mem (⟨1, h1⟩ : {t : ℕ | _}.Nonempty)
    rw [← minReconstructibleProfileSize_def, hz] at hmem
    exact h0 hmem
  exact Nat.le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hne)

/-- For $q \ge 2$, every $q$-coloring profile of size $t \ge 1$ contains $\mathcal{A}_q$, so
$T_{\min}(q, q) = 1$. -/
theorem minUniversalProfileSize_self {q : ℕ} (hq : 2 ≤ q) :
    minUniversalProfileSize q q = 1 := by
  have h1 : 1 ∈ {T : ℕ | ∀ (t : ℕ), T ≤ t → ∀ I : Fin t → Finset (Fin q),
      IsColoringProfile q I → IsProfileReconstructible I} := by
    intro t ht I hI
    have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp (by omega)
    refine isProfileReconstructible_of_eq_alphabet I ⟨⟨0, by omega⟩, ?_⟩
    exact Finset.eq_univ_of_card _ (by simp [hI.2])
  have h0 : 0 ∉ {T : ℕ | ∀ (t : ℕ), T ≤ t → ∀ I : Fin t → Finset (Fin q),
      IsColoringProfile q I → IsProfileReconstructible I} := by
    intro h
    have hrec := h 0 le_rfl (fun i ↦ Fin.elim0 i)
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    have hcard := (isProfileReconstructible_iff_card_outputSet_eq _).mp hrec 1
    have hout : (outputSet q 1 (fun i : Fin 0 ↦ Fin.elim0 i)).card ≤ 1 := by
      have : (outputSet q 1 (fun i : Fin 0 ↦ Fin.elim0 i)) ⊆ {fun i : Fin 0 ↦ Fin.elim0 i} := by
        intro y _
        simp only [Finset.mem_singleton]
        ext i
        exact Fin.elim0 i
      exact (Finset.card_le_card this).trans (by simp)
    simp only [pow_one] at hcard
    omega
  have hle : minUniversalProfileSize q q ≤ 1 := Nat.sInf_le h1
  have hne : minUniversalProfileSize q q ≠ 0 := by
    intro hz
    have hmem := Nat.sInf_mem (⟨1, h1⟩ : {T : ℕ | _}.Nonempty)
    rw [← minUniversalProfileSize_def, hz] at hmem
    exact h0 hmem
  exact Nat.le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hne)

end ColoringChannelDefs

end Papers.arxiv_2508_02229
