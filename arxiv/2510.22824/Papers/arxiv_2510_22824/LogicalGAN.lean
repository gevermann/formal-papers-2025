module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Logical GANs:
   Adversarial Learning through Ehrenfeucht Fraisse Games", arXiv:2510.22824 (v1),
   https://arxiv.org/abs/2510.22824v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22824.ExtensionProbe
public import Papers.arxiv_2510_22824.DigraphCaseStudy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logical GAN Architecture and Idealized Equilibrium

This module formalizes Section 4.2 (*Architecture*, Definition 4.3), Section 4.3 (*Losses and
Equilibrium (idealized)*, Proposition 4.4 and the binary cross-entropy adversarial min-max
characterization), and the Section 7 support-level model-matching guarantee of Mirco A. Mannucci,
*Logical GANs: Adversarial Learning through Ehrenfeucht--Fraïssé Games* (`arXiv:2510.22824v1`),
together with a concrete non-degenerate digraph instantiation from Section 7.4. All results are
proved under standard Lean axioms.

## Source correspondence

- **Section 4.2, Definition 4.3** (`\label{def:logical_gan}`, `main.tex:166-175`): depth-$k$
  bounded discriminators (`IsDepthBoundedDiscriminator`, Hintikka-code factorization, sentence
  indicators `sentenceIndicator`) and the normalized `LogicalGAN` architecture with pushforward
  generator distribution `LogicalGAN.pGen`.
- **Section 4.3, Proposition 4.4** (`\label{prop:equilibrium}`, `main.tex:182-188`): equivalence
  among depth-$k$ discriminator equilibrium (`IsDiscriminatorEquilibrium`), bounded `[0, 1]`
  discriminator equilibrium (`isDiscriminatorEquilibrium_iff_bounded01`), distributional
  $\mathrm{FO}_k$-equivalence (`IsDistributionalDepthEquiv`, `prop_equilibrium_iff`,
  `prop_equilibrium_tfae`), Hintikka-code weight equality (`hintikkaCodeWeight`), and the binary
  cross-entropy min-max saddle-point characterization (`adversarialValue`,
  `adversarialValue_const_half`, `adversarialValue_le_of_isDiscriminatorEquilibrium`,
  `isDiscriminatorEquilibrium_iff_adversarialValue_le`).
- **Section 7, support-level EF and Extension-Probe guarantee** (`main.tex:188, 350`): every
  generated structure in the support of a Logical GAN at equilibrium is depth-$k$ EF-equivalent
  to a target model and wins $\mathrm{EP}_k(T)$ (`equilibrium_support_exists_duplicatorWinsEF`,
  `equilibrium_support_exists_model_duplicatorWinsEF`, `equilibrium_support_extensionProbeWins`,
  and the wired `LogicalGAN` theorems).
- **Non-vacuity and concrete digraph instantiation**: `LogicalGAN` instantiated on the directed
  $3$-cycle and bi-directed $3$-cycle family at depth $k = 3$ with target theory
  $\{\varphi_{\mathrm{out}\ge 2}\}$ (`digraphEquilibriumGAN`, `digraphNonEquilibriumGAN`).
-/

public section

namespace Papers.arxiv_2510_22824

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Depth-Bounded Discriminators and Logical GAN Architecture -/

section LogicalGANArchitecture

variable {L : Language.{u, v}} [L.IsRelational]
variable {ι : Type*} (S : ι → Type w) [∀ i, L.Structure (S i)]

/-- A discriminator `D : ι → ℝ` on an indexed family `S` of `L`-structures is bounded by the
depth-$k$ first-order fragment $\mathrm{FO}_k$ if it assigns equal scores to structures where
Duplicator wins $EF_k(S_i, S_j)$. -/
def IsDepthBoundedDiscriminator (L : Language.{u, v}) [L.IsRelational]
    {ι : Type*} (S : ι → Type w) [∀ i, L.Structure (S i)] (k : ℕ) (D : ι → ℝ) : Prop :=
  ∀ i j : ι, DuplicatorWinsEF L k (S i) (S j) → D i = D j
/-- Unfolding characterization of `IsDepthBoundedDiscriminator`. -/
@[simp, grind =] theorem isDepthBoundedDiscriminator_iff {k : ℕ} {D : ι → ℝ} :
    IsDepthBoundedDiscriminator L S k D ↔
      ∀ i j : ι, DuplicatorWinsEF L k (S i) (S j) → D i = D j := Iff.rfl
/-- Constant functions are depth-$k$ bounded discriminators at every depth $k$. -/
theorem isDepthBoundedDiscriminator_const (k : ℕ) (c : ℝ) :
    IsDepthBoundedDiscriminator L S k (fun _ ↦ c) := fun _ _ _ ↦ rfl
/-- Depth-$k$ boundedness is upward monotone in the round bound $k$. -/
theorem IsDepthBoundedDiscriminator.mono {k₁ k₂ : ℕ} {D : ι → ℝ}
    (hk : k₁ ≤ k₂) (hD : IsDepthBoundedDiscriminator L S k₁ D) :
    IsDepthBoundedDiscriminator L S k₂ D := fun i j hwin ↦ hD i j (hwin.of_le hk)
/-- A discriminator is depth-$k$ bounded iff it is invariant under empty-tuple Hintikka codes. -/
theorem isDepthBoundedDiscriminator_iff_hintikkaCode {k : ℕ} {D : ι → ℝ} :
    IsDepthBoundedDiscriminator L S k D ↔
      ∀ i j : ι, L.hintikkaCode k (Fin.elim0 : Fin 0 → S i) =
        L.hintikkaCode k (Fin.elim0 : Fin 0 → S j) → D i = D j := by
  simp only [isDepthBoundedDiscriminator_iff, duplicatorWinsEF_iff_hintikkaCode_eq]
/-- Over a finite relational signature, depth-$k$ boundedness is invariance under
`SentenceIndistinguishableUpTo L k`. -/
theorem isDepthBoundedDiscriminator_iff_boundedRankEquiv [Finite (Σ l, L.Relations l)]
    {k : ℕ} {D : ι → ℝ} :
    IsDepthBoundedDiscriminator L S k D ↔
      ∀ i j : ι, SentenceIndistinguishableUpTo L k (S i) (S j) → D i = D j := by
  simp only [isDepthBoundedDiscriminator_iff, ef_characterization]
/-- Any readout `f : L.HintikkaCode k 0 → ℝ` induces a depth-$k$ bounded discriminator. -/
theorem isDepthBoundedDiscriminator_of_comp_hintikkaCode (k : ℕ) (f : L.HintikkaCode k 0 → ℝ) :
    IsDepthBoundedDiscriminator L S k
      (fun i ↦ f (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i))) := by
  rw [isDepthBoundedDiscriminator_iff_hintikkaCode]; exact fun _ _ hcode ↦ congrArg f hcode

/-- Every depth-$k$ bounded discriminator factors through `L.hintikkaCode k Fin.elim0`. -/
theorem IsDepthBoundedDiscriminator.exists_comp_hintikkaCode {k : ℕ} {D : ι → ℝ}
    (hD : IsDepthBoundedDiscriminator L S k D) :
    ∃ f : L.HintikkaCode k 0 → ℝ,
      ∀ i : ι, D i = f (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i)) := by
  classical
  refine ⟨fun c ↦
    if h : ∃ j : ι, L.hintikkaCode k (Fin.elim0 : Fin 0 → S j) = c then D (Classical.choose h)
    else 0, fun i ↦ ?_⟩
  dsimp only
  have hex : ∃ j : ι, L.hintikkaCode k (Fin.elim0 : Fin 0 → S j) =
      L.hintikkaCode k (Fin.elim0 : Fin 0 → S i) := ⟨i, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (isDepthBoundedDiscriminator_iff_hintikkaCode (S := S)).mp hD i
    (Classical.choose hex) (Classical.choose_spec hex).symm

/-- A discriminator `D : ι → ℝ` is depth-$k$ bounded iff it factors through
`L.hintikkaCode k Fin.elim0`. -/
theorem isDepthBoundedDiscriminator_iff_exists_comp_hintikkaCode {k : ℕ} {D : ι → ℝ} :
    IsDepthBoundedDiscriminator L S k D ↔
      ∃ f : L.HintikkaCode k 0 → ℝ,
        ∀ i : ι, D i = f (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i)) := by
  refine ⟨IsDepthBoundedDiscriminator.exists_comp_hintikkaCode (S := S), ?_⟩
  rintro ⟨f, hf⟩; rw [funext hf]; exact isDepthBoundedDiscriminator_of_comp_hintikkaCode S k f

/-- First-order sentence indicator discriminator: assigns `1` when `(S i) ⊨ φ` and `0` otherwise. -/
noncomputable def sentenceIndicator (L : Language.{u, v}) {ι : Type*}
    (S : ι → Type w) [∀ i, L.Structure (S i)] (φ : L.Sentence) : ι → ℝ := by
  classical exact fun i ↦ if (S i) ⊨ φ then 1 else 0
omit [L.IsRelational] in
/-- Evaluation of `sentenceIndicator` at index `i`. -/
theorem sentenceIndicator_apply (φ : L.Sentence) (i : ι) :
    sentenceIndicator L S φ i = by classical exact if (S i) ⊨ φ then 1 else 0 := by rfl
omit [L.IsRelational] in
/-- `sentenceIndicator` evaluates to `1` when `(S i) ⊨ φ`. -/
@[simp] theorem sentenceIndicator_of_realize {φ : L.Sentence} {i : ι} (h : (S i) ⊨ φ) :
    sentenceIndicator L S φ i = 1 := by classical simp [sentenceIndicator, h]
omit [L.IsRelational] in
/-- `sentenceIndicator` evaluates to `0` when `¬ (S i) ⊨ φ`. -/
@[simp] theorem sentenceIndicator_of_not_realize {φ : L.Sentence} {i : ι} (h : ¬ (S i) ⊨ φ) :
    sentenceIndicator L S φ i = 0 := by classical simp [sentenceIndicator, h]
omit [L.IsRelational] in
/-- `sentenceIndicator` is nonnegative. -/
theorem sentenceIndicator_nonneg (φ : L.Sentence) (i : ι) :
    0 ≤ sentenceIndicator L S φ i := by
  classical rw [sentenceIndicator_apply]; split_ifs <;> norm_num
omit [L.IsRelational] in
/-- `sentenceIndicator` is bounded above by `1`. -/
theorem sentenceIndicator_le_one (φ : L.Sentence) (i : ι) :
    sentenceIndicator L S φ i ≤ 1 := by
  classical rw [sentenceIndicator_apply]; split_ifs <;> norm_num
/-- Any sentence of quantifier rank at most $k$ induces a depth-$k$ bounded indicator
discriminator. -/
theorem isDepthBoundedDiscriminator_sentenceIndicator {k : ℕ} {φ : L.Sentence}
    (hφ : BoundedFormula.quantifierRank φ ≤ k) :
    IsDepthBoundedDiscriminator L S k (sentenceIndicator L S φ) := by
  intro i j hwin
  have hiff : ((S i) ⊨ φ) ↔ ((S j) ⊨ φ) :=
    sentenceIndistinguishableUpTo_iff.mp hwin.sentenceIndistinguishableUpTo φ hφ
  classical simp only [sentenceIndicator, hiff]

/-- A Logical GAN over a finite latent space `Ω`, a finite family of `L`-structures `S`,
logical depth budget `k`, and target theory `T`, equipped with normalized probability
distributions `pLatent` and `pTarget`. -/
@[ext]
structure LogicalGAN (L : Language.{u, v}) [L.IsRelational] (Ω ι : Type*) [Fintype Ω] [Fintype ι]
    (S : ι → Type w) [∀ i, L.Structure (S i)] (k : ℕ) (T : L.Theory) where
  /-- Generator mapping latent codes `ω : Ω` to candidate structures `S (generator ω)`. -/
  generator : Ω → ι
  /-- Latent space probability distribution `pLatent : Ω → ℝ`. -/
  pLatent : Ω → ℝ
  /-- Nonnegativity of the latent probability weights. -/
  pLatent_nonneg : ∀ ω : Ω, 0 ≤ pLatent ω
  /-- Normalization of `pLatent` to total mass `1`. -/
  sum_pLatent : ∑ ω : Ω, pLatent ω = 1
  /-- Discriminator scoring candidate structures in the family `S`. -/
  discriminator : ι → ℝ
  /-- Architectural constraint bounding the discriminator to $\mathrm{FO}_k$. -/
  discriminator_depthBounded : IsDepthBoundedDiscriminator L S k discriminator
  /-- Target probability distribution over reference prototype structures in `S`. -/
  pTarget : ι → ℝ
  /-- Nonnegativity of the target prototype probability weights. -/
  pTarget_nonneg : ∀ i : ι, 0 ≤ pTarget i
  /-- Normalization of `pTarget` to total mass `1`. -/
  sum_pTarget : ∑ i : ι, pTarget i = 1
  /-- Every structure in the support of `pTarget` is a model of the target theory `T`. -/
  pTarget_models : ∀ i : ι, pTarget i ≠ 0 → (S i) ⊨ T

namespace LogicalGAN

variable {Ω : Type*} [Fintype Ω] [Fintype ι] {S : ι → Type w} [∀ i, L.Structure (S i)]
variable {k : ℕ} {T : L.Theory}

/-- Induced generator pushforward probability distribution on the structure family `ι`. -/
noncomputable def pGen (gan : LogicalGAN L Ω ι S k T) (i : ι) : ℝ := by
  classical exact ∑ ω : Ω with gan.generator ω = i, gan.pLatent ω
/-- Definitional unfolding of `LogicalGAN.pGen`. -/
theorem pGen_def (gan : LogicalGAN L Ω ι S k T) (i : ι) :
    gan.pGen i = by classical exact ∑ ω : Ω with gan.generator ω = i, gan.pLatent ω := by rfl
/-- The pushforward generator weights `gan.pGen` are nonnegative. -/
theorem pGen_nonneg (gan : LogicalGAN L Ω ι S k T) (i : ι) : 0 ≤ gan.pGen i := by
  classical rw [pGen_def]; exact Finset.sum_nonneg fun ω _ ↦ gan.pLatent_nonneg ω
/-- Total pushforward generator weight equals total latent weight. -/
theorem sum_pGen (gan : LogicalGAN L Ω ι S k T) :
    ∑ i : ι, gan.pGen i = ∑ ω : Ω, gan.pLatent ω := by
  classical simp only [pGen_def]; exact Finset.sum_fiberwise Finset.univ gan.generator gan.pLatent
/-- The pushforward generator distribution `gan.pGen` sums to `1`. -/
theorem sum_pGen_eq_one (gan : LogicalGAN L Ω ι S k T) : ∑ i : ι, gan.pGen i = 1 := by
  rw [gan.sum_pGen, gan.sum_pLatent]
/-- Any latent code with positive latent probability maps into the support of `gan.pGen`. -/
theorem pGen_pos_of_pLatent_pos (gan : LogicalGAN L Ω ι S k T) {ω : Ω}
    (hω : 0 < gan.pLatent ω) : 0 < gan.pGen (gan.generator ω) := by
  classical
  rw [pGen_def]
  have hmem : ω ∈ Finset.univ.filter (fun ω' : Ω ↦ gan.generator ω' = gan.generator ω) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩
  exact lt_of_lt_of_le hω (Finset.single_le_sum (fun ω' _ ↦ gan.pLatent_nonneg ω') hmem)

end LogicalGAN

end LogicalGANArchitecture

/-! ### Idealized Equilibrium and Adversarial Min-Max Characterization -/

section IdealizedEquilibrium

variable {L : Language.{u, v}} [L.IsRelational]
variable {ι : Type*} [Fintype ι] (S : ι → Type w) [∀ i, L.Structure (S i)]

/-- Expected discriminator score $\mathbb{E}_{i \sim p}[D(S_i)] = \sum_i p(i) D(i)$. -/
def expectedScore (p : ι → ℝ) (D : ι → ℝ) : ℝ := ∑ i : ι, p i * D i
/-- Definitional unfolding of `expectedScore`. -/
theorem expectedScore_def (p : ι → ℝ) (D : ι → ℝ) :
    expectedScore p D = ∑ i : ι, p i * D i := by rfl

/-- Expected satisfaction probability $\mathbb{P}_{i \sim p}[S_i \models \varphi]$ of a sentence
`φ : L.Sentence` under distribution `p : ι → ℝ`. -/
noncomputable def sentenceProb (S : ι → Type w) [∀ i, L.Structure (S i)]
    (p : ι → ℝ) (φ : L.Sentence) : ℝ := by
  classical exact ∑ i : ι with (S i) ⊨ φ, p i
omit [L.IsRelational] in
/-- Definitional unfolding of `sentenceProb`. -/
theorem sentenceProb_def (p : ι → ℝ) (φ : L.Sentence) :
    sentenceProb S p φ = by classical exact ∑ i : ι with (S i) ⊨ φ, p i := by rfl
omit [L.IsRelational] in
/-- The expected score of `sentenceIndicator L S φ` equals `sentenceProb S p φ`. -/
@[simp] theorem expectedScore_sentenceIndicator (p : ι → ℝ) (φ : L.Sentence) :
    expectedScore p (sentenceIndicator L S φ) = sentenceProb S p φ := by
  classical
  simp only [expectedScore_def, sentenceIndicator_apply, sentenceProb_def, mul_ite, mul_one,
    mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Pushforward weight assigned by `p : ι → ℝ` to a depth-$k$ Hintikka code `c`. -/
noncomputable def hintikkaCodeWeight (S : ι → Type w) [∀ i, L.Structure (S i)]
    (k : ℕ) (p : ι → ℝ) (c : L.HintikkaCode k 0) : ℝ := by
  classical exact ∑ i : ι with L.hintikkaCode k (Fin.elim0 : Fin 0 → S i) = c, p i
/-- Definitional unfolding of `hintikkaCodeWeight`. -/
theorem hintikkaCodeWeight_def (k : ℕ) (p : ι → ℝ) (c : L.HintikkaCode k 0) :
    hintikkaCodeWeight S k p c =
      by classical exact ∑ i : ι with L.hintikkaCode k (Fin.elim0 : Fin 0 → S i) = c, p i := by rfl
/-- Pushforward Hintikka-code weights of a nonnegative distribution are nonnegative. -/
theorem hintikkaCodeWeight_nonneg {k : ℕ} {p : ι → ℝ} (hp : ∀ i : ι, 0 ≤ p i)
    (c : L.HintikkaCode k 0) : 0 ≤ hintikkaCodeWeight S k p c := by
  classical rw [hintikkaCodeWeight_def]; exact Finset.sum_nonneg fun i _ ↦ hp i
/-- Over a finite relational signature, `M ⊨ c.toFormula` iff `M` has depth-$k$ Hintikka code
`c`. -/
theorem sentence_realize_hintikkaCode_toFormula_iff [Finite (Σ l, L.Relations l)]
    {M : Type w} [L.Structure M] {k : ℕ} (c : L.HintikkaCode k 0) :
    (M ⊨ c.toFormula) ↔ L.hintikkaCode k (Fin.elim0 : Fin 0 → M) = c := by
  rw [sentence_realize_iff_boundedFormula_realize_elim0,
    HintikkaCode.realize_toFormula_iff_hintikkaCode_eq]
/-- Over a finite relational signature, `sentenceProb S p c.toFormula` equals
`hintikkaCodeWeight S k p c`. -/
@[simp] theorem sentenceProb_hintikkaCode_toFormula [Finite (Σ l, L.Relations l)]
    (k : ℕ) (p : ι → ℝ) (c : L.HintikkaCode k 0) :
    sentenceProb S p c.toFormula = hintikkaCodeWeight S k p c := by
  classical
  simp only [sentenceProb_def, hintikkaCodeWeight_def, sentence_realize_hintikkaCode_toFormula_iff]

/-- Depth-$k$ discriminator equilibrium: no depth-$k$ bounded discriminator distinguishes `pGen`
from `pTarget` in expectation. -/
def IsDiscriminatorEquilibrium (L : Language.{u, v}) [L.IsRelational]
    (S : ι → Type w) [∀ i, L.Structure (S i)] (k : ℕ) (pGen pTarget : ι → ℝ) : Prop :=
  ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
    expectedScore pGen D = expectedScore pTarget D
/-- Unfolding characterization of `IsDiscriminatorEquilibrium`. -/
@[simp, grind =] theorem isDiscriminatorEquilibrium_iff {k : ℕ} {pGen pTarget : ι → ℝ} :
    IsDiscriminatorEquilibrium L S k pGen pTarget ↔
      ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
        expectedScore pGen D = expectedScore pTarget D := Iff.rfl

/-- Distributional $\mathrm{FO}_k$-equivalence: `pGen` and `pTarget` assign equal satisfaction
probability to every first-order sentence of quantifier rank at most $k$. -/
def IsDistributionalDepthEquiv (L : Language.{u, v})
    (S : ι → Type w) [∀ i, L.Structure (S i)] (k : ℕ) (pGen pTarget : ι → ℝ) : Prop :=
  ∀ φ : L.Sentence, BoundedFormula.quantifierRank φ ≤ k →
    sentenceProb S pGen φ = sentenceProb S pTarget φ
omit [L.IsRelational] in
/-- Unfolding characterization of `IsDistributionalDepthEquiv`. -/
@[simp, grind =] theorem isDistributionalDepthEquiv_iff {k : ℕ} {pGen pTarget : ι → ℝ} :
    IsDistributionalDepthEquiv L S k pGen pTarget ↔
      ∀ φ : L.Sentence, BoundedFormula.quantifierRank φ ≤ k →
        sentenceProb S pGen φ = sentenceProb S pTarget φ := Iff.rfl

/-- Depth-$k$ discriminator equilibrium implies distributional $\mathrm{FO}_k$-equivalence. -/
theorem IsDiscriminatorEquilibrium.isDistributionalDepthEquiv {k : ℕ} {pGen pTarget : ι → ℝ}
    (heq : IsDiscriminatorEquilibrium L S k pGen pTarget) :
    IsDistributionalDepthEquiv L S k pGen pTarget := by
  intro φ hφ
  have hD := heq (sentenceIndicator L S φ) (isDepthBoundedDiscriminator_sentenceIndicator S hφ)
  rwa [expectedScore_sentenceIndicator, expectedScore_sentenceIndicator] at hD
/-- Over a finite relational signature, distributional $\mathrm{FO}_k$-equivalence implies equality
of pushforward weights on every depth-$k$ Hintikka code. -/
theorem IsDistributionalDepthEquiv.hintikkaCodeWeight_eq [Finite (Σ l, L.Relations l)]
    {k : ℕ} {pGen pTarget : ι → ℝ}
    (hdist : IsDistributionalDepthEquiv L S k pGen pTarget) (c : L.HintikkaCode k 0) :
    hintikkaCodeWeight S k pGen c = hintikkaCodeWeight S k pTarget c := by
  have hφ := hdist c.toFormula c.quantifierRank_toFormula_le
  rwa [sentenceProb_hintikkaCode_toFormula, sentenceProb_hintikkaCode_toFormula] at hφ

private theorem expectedScore_eq_sum_hintikkaCodeWeight {k : ℕ} (p : ι → ℝ)
    (f : L.HintikkaCode k 0 → ℝ) :
    expectedScore p (fun i ↦ f (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i))) = by
      classical
      exact ∑ c ∈ Finset.univ.image (fun i : ι ↦ L.hintikkaCode k (Fin.elim0 : Fin 0 → S i)),
        hintikkaCodeWeight S k p c * f c := by
  classical
  rw [expectedScore_def,
    ← Finset.sum_fiberwise_of_maps_to (g := fun i : ι ↦ L.hintikkaCode k (Fin.elim0 : Fin 0 → S i))
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hintikkaCodeWeight_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- Equality of pushforward weights on all depth-$k$ Hintikka codes implies depth-$k$ discriminator
equilibrium. -/
theorem isDiscriminatorEquilibrium_of_hintikkaCodeWeight_eq {k : ℕ} {pGen pTarget : ι → ℝ}
    (hw : ∀ c : L.HintikkaCode k 0,
      hintikkaCodeWeight S k pGen c = hintikkaCodeWeight S k pTarget c) :
    IsDiscriminatorEquilibrium L S k pGen pTarget := by
  intro D hD; obtain ⟨f, hf⟩ := hD.exists_comp_hintikkaCode
  rw [funext hf, expectedScore_eq_sum_hintikkaCodeWeight S pGen f,
    expectedScore_eq_sum_hintikkaCodeWeight S pTarget f]
  classical exact Finset.sum_congr rfl fun c _ ↦ by rw [hw c]

/-- Over any relational language, depth-$k$ discriminator equilibrium is equivalent to equality of
pushforward weights on all depth-$k$ Hintikka codes. -/
theorem isDiscriminatorEquilibrium_iff_hintikkaCodeWeight_eq {k : ℕ} {pGen pTarget : ι → ℝ} :
    IsDiscriminatorEquilibrium L S k pGen pTarget ↔
      ∀ c : L.HintikkaCode k 0,
        hintikkaCodeWeight S k pGen c = hintikkaCodeWeight S k pTarget c := by
  refine ⟨fun heq c ↦ ?_, isDiscriminatorEquilibrium_of_hintikkaCodeWeight_eq S⟩
  classical
  let indC : L.HintikkaCode k 0 → ℝ := fun d ↦ if d = c then 1 else 0
  have hD := heq (fun i ↦ indC (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i)))
    (isDepthBoundedDiscriminator_of_comp_hintikkaCode S k indC)
  simpa only [expectedScore_def, indC, mul_ite, mul_one, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, hintikkaCodeWeight_def] using hD

/-- Depth-$k$ discriminator equilibrium over all real-valued depth-$k$ discriminators is equivalent
to equilibrium over `[0, 1]`-valued depth-$k$ discriminators. -/
theorem isDiscriminatorEquilibrium_iff_bounded01 {k : ℕ} {pGen pTarget : ι → ℝ} :
    IsDiscriminatorEquilibrium L S k pGen pTarget ↔
      ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
        (∀ i : ι, 0 ≤ D i ∧ D i ≤ 1) → expectedScore pGen D = expectedScore pTarget D := by
  refine ⟨fun heq D hD _ ↦ heq D hD, fun h01 ↦ ?_⟩
  rw [isDiscriminatorEquilibrium_iff_hintikkaCodeWeight_eq]; intro c; classical
  let indC : L.HintikkaCode k 0 → ℝ := fun d ↦ if d = c then 1 else 0
  have hD := h01 (fun i ↦ indC (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i)))
    (isDepthBoundedDiscriminator_of_comp_hintikkaCode S k indC)
    (fun i ↦ by dsimp only [indC]; split_ifs <;> norm_num)
  simpa only [expectedScore_def, indC, mul_ite, mul_one, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, hintikkaCodeWeight_def] using hD

/-- Over a finite relational signature, depth-$k$ discriminator equilibrium is equivalent to
distributional $\mathrm{FO}_k$-equivalence. -/
theorem prop_equilibrium_iff [Finite (Σ l, L.Relations l)] {k : ℕ} {pGen pTarget : ι → ℝ} :
    IsDiscriminatorEquilibrium L S k pGen pTarget ↔
      IsDistributionalDepthEquiv L S k pGen pTarget :=
  ⟨IsDiscriminatorEquilibrium.isDistributionalDepthEquiv S, fun hdist ↦
    isDiscriminatorEquilibrium_of_hintikkaCodeWeight_eq S hdist.hintikkaCodeWeight_eq⟩

/-- Over a finite relational signature, depth-$k$ discriminator equilibrium, distributional
$\mathrm{FO}_k$-equivalence, and Hintikka-code pushforward weight equality are equivalent. -/
theorem prop_equilibrium_tfae [Finite (Σ l, L.Relations l)] (k : ℕ) (pGen pTarget : ι → ℝ) :
    List.TFAE [IsDiscriminatorEquilibrium L S k pGen pTarget,
      IsDistributionalDepthEquiv L S k pGen pTarget,
      ∀ c : L.HintikkaCode k 0,
        hintikkaCodeWeight S k pGen c = hintikkaCodeWeight S k pTarget c] := by
  tfae_have 1 → 2 := IsDiscriminatorEquilibrium.isDistributionalDepthEquiv S
  tfae_have 2 → 3 := IsDistributionalDepthEquiv.hintikkaCodeWeight_eq S
  tfae_have 3 → 1 := isDiscriminatorEquilibrium_of_hintikkaCodeWeight_eq S
  tfae_finish

/-- Binary cross-entropy adversarial objective
$V(G, D) = \sum_i (p_{\mathrm{target}}(i) \log D(i) + p_{\mathrm{gen}}(i) \log(1 - D(i)))$. -/
noncomputable def adversarialValue (pGen pTarget D : ι → ℝ) : ℝ :=
  ∑ i : ι, (pTarget i * Real.log (D i) + pGen i * Real.log (1 - D i))
/-- Definitional unfolding of `adversarialValue`. -/
theorem adversarialValue_def (pGen pTarget D : ι → ℝ) :
    adversarialValue pGen pTarget D =
      ∑ i : ι, (pTarget i * Real.log (D i) + pGen i * Real.log (1 - D i)) := by rfl

/-- For normalized probability distributions `pGen` and `pTarget`, the constant discriminator
$D \equiv 1/2$ achieves the saddle-point value $-\log 4 = -2 \log 2$. -/
theorem adversarialValue_const_half {pGen pTarget : ι → ℝ}
    (hSumGen : ∑ i : ι, pGen i = 1) (hSumTarget : ∑ i : ι, pTarget i = 1) :
    adversarialValue pGen pTarget (fun _ ↦ (1 : ℝ) / 2) = -(2 * Real.log 2) := by
  have h12 : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [adversarialValue_def, Finset.sum_add_distrib]
  simp_rw [h12, hlog, ← Finset.sum_mul, hSumTarget, hSumGen]; ring

/-- At depth-$k$ discriminator equilibrium, every `(0, 1)`-valued depth-$k$ bounded discriminator
has binary cross-entropy adversarial value at most $-2 \log 2$. -/
theorem adversarialValue_le_of_isDiscriminatorEquilibrium {k : ℕ} {pGen pTarget : ι → ℝ}
    (hGen : ∀ i : ι, 0 ≤ pGen i) (hSumGen : ∑ i : ι, pGen i = 1)
    (heq : IsDiscriminatorEquilibrium L S k pGen pTarget)
    {D : ι → ℝ} (hD : IsDepthBoundedDiscriminator L S k D)
    (hD01 : ∀ i : ι, 0 < D i ∧ D i < 1) :
    adversarialValue pGen pTarget D ≤ -(2 * Real.log 2) := by
  have heqLog : ∑ i : ι, pGen i * Real.log (D i) = ∑ i : ι, pTarget i * Real.log (D i) :=
    heq (fun i ↦ Real.log (D i)) fun i j hwin ↦ congrArg Real.log (hD i j hwin)
  have hlog4 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    have h4 : (1 : ℝ) / 4 = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h4, Real.log_inv, Real.log_pow]; norm_num
  rw [adversarialValue_def, Finset.sum_add_distrib, ← heqLog, ← Finset.sum_add_distrib]
  calc ∑ i : ι, (pGen i * Real.log (D i) + pGen i * Real.log (1 - D i))
      = ∑ i : ι, pGen i * Real.log (D i * (1 - D i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_add, Real.log_mul (hD01 i).1.ne' (sub_pos.mpr (hD01 i).2).ne']
    _ ≤ ∑ i : ι, pGen i * Real.log ((1 : ℝ) / 4) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hGen i)
        exact Real.log_le_log (mul_pos (hD01 i).1 (sub_pos.mpr (hD01 i).2))
          (by nlinarith [sq_nonneg (D i - (1 : ℝ) / 2)])
    _ = -(2 * Real.log 2) := by rw [← Finset.sum_mul, hSumGen, one_mul, hlog4]

private theorem eq_of_weighted_log_nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
      a * (Real.log t - Real.log ((1 : ℝ) / 2)) +
        b * (Real.log (1 - t) - Real.log ((1 : ℝ) / 2)) ≤ 0) : a = b := by
  by_contra hne
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := lt_of_le_of_ne hb hne
    have h1 := h ((1 : ℝ) / 4) (by norm_num) (by norm_num)
    have hlog : Real.log ((1 : ℝ) / 2) < Real.log (1 - (1 : ℝ) / 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    nlinarith
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have h1 := h ((3 : ℝ) / 4) (by norm_num) (by norm_num)
      have hlog : Real.log ((1 : ℝ) / 2) < Real.log ((3 : ℝ) / 4) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith
    · let t : ℝ := a / (a + b)
      have hab : 0 < a + b := add_pos ha_pos hb_pos
      have ht0 : 0 < t := div_pos ha_pos hab
      have ht1 : t < 1 := (div_lt_one hab).mpr (by linarith)
      have h1mt : 1 - t = b / (a + b) := by dsimp only [t]; field_simp [hab.ne']; ring
      have h1 := h t ht0 ht1
      have hx_ne : (a + b) / (2 * a) ≠ 1 := fun heq ↦
        hne (by have := (div_eq_one_iff_eq (by positivity)).mp heq; linarith)
      have hlogx : Real.log ((a + b) / (2 * a)) < (a + b) / (2 * a) - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hab (by positivity)) hx_ne
      have hlogy : Real.log ((a + b) / (2 * b)) ≤ (a + b) / (2 * b) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hab (by positivity))
      have hdiff_a : Real.log t - Real.log ((1 : ℝ) / 2) = -Real.log ((a + b) / (2 * a)) := by
        rw [← Real.log_inv, inv_div, ← Real.log_div ht0.ne' (by norm_num)]
        congr 1; dsimp only [t]; field_simp [hab.ne']
      have hdiff_b :
          Real.log (1 - t) - Real.log ((1 : ℝ) / 2) = -Real.log ((a + b) / (2 * b)) := by
        rw [← Real.log_inv, inv_div, ← Real.log_div (sub_pos.mpr ht1).ne' (by norm_num)]
        congr 1; rw [h1mt]; field_simp [hab.ne']
      have ha_mul : a * Real.log ((a + b) / (2 * a)) < (b - a) / 2 := by
        have := mul_lt_mul_of_pos_left hlogx ha_pos
        have : a * ((a + b) / (2 * a) - 1) = (b - a) / 2 := by field_simp [ha_pos.ne']; ring
        linarith
      have hb_mul : b * Real.log ((a + b) / (2 * b)) ≤ (a - b) / 2 := by
        have := mul_le_mul_of_nonneg_left hlogy hb_pos.le
        have : b * ((a + b) / (2 * b) - 1) = (a - b) / 2 := by field_simp [hb_pos.ne']; ring
        linarith
      rw [hdiff_a, hdiff_b] at h1; linarith

/-- Min-max optimality under the binary cross-entropy adversarial objective over `(0, 1)`-valued
depth-$k$ bounded discriminators forces equality of all depth-$k$ Hintikka-code weights. -/
theorem hintikkaCodeWeight_eq_of_adversarialValue_le {k : ℕ} {pGen pTarget : ι → ℝ}
    (hGen : ∀ i : ι, 0 ≤ pGen i) (hSumGen : ∑ i : ι, pGen i = 1)
    (hTarget : ∀ i : ι, 0 ≤ pTarget i) (hSumTarget : ∑ i : ι, pTarget i = 1)
    (hopt : ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
      (∀ i : ι, 0 < D i ∧ D i < 1) → adversarialValue pGen pTarget D ≤ -(2 * Real.log 2))
    (c : L.HintikkaCode k 0) :
    hintikkaCodeWeight S k pGen c = hintikkaCodeWeight S k pTarget c := by
  classical
  symm
  refine eq_of_weighted_log_nonpos (hintikkaCodeWeight_nonneg S hTarget c)
    (hintikkaCodeWeight_nonneg S hGen c) fun t ht0 ht1 ↦ ?_
  let f : L.HintikkaCode k 0 → ℝ := fun d ↦ if d = c then t else (1 : ℝ) / 2
  let D : ι → ℝ := fun i ↦ f (L.hintikkaCode k (Fin.elim0 : Fin 0 → S i))
  have hle := hopt D (isDepthBoundedDiscriminator_of_comp_hintikkaCode S k f)
    (fun i ↦ by dsimp only [D, f]; split_ifs <;> constructor <;> linarith)
  have hsub : adversarialValue pGen pTarget D -
      adversarialValue pGen pTarget (fun _ ↦ (1 : ℝ) / 2) ≤ 0 := by
    rw [adversarialValue_const_half hSumGen hSumTarget]; linarith
  have hdiff : adversarialValue pGen pTarget D -
      adversarialValue pGen pTarget (fun _ ↦ (1 : ℝ) / 2) =
      hintikkaCodeWeight S k pTarget c * (Real.log t - Real.log ((1 : ℝ) / 2)) +
        hintikkaCodeWeight S k pGen c * (Real.log (1 - t) - Real.log ((1 : ℝ) / 2)) := by
    have h12 : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
    rw [adversarialValue_def, adversarialValue_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : ι,
        (pTarget i * Real.log (D i) + pGen i * Real.log (1 - D i)) -
          (pTarget i * Real.log ((1 : ℝ) / 2) + pGen i * Real.log (1 - (1 : ℝ) / 2)) =
        (if L.hintikkaCode k (Fin.elim0 : Fin 0 → S i) = c then
          pTarget i * (Real.log t - Real.log ((1 : ℝ) / 2)) else 0) +
        (if L.hintikkaCode k (Fin.elim0 : Fin 0 → S i) = c then
          pGen i * (Real.log (1 - t) - Real.log ((1 : ℝ) / 2)) else 0) := fun i ↦ by
      dsimp only [D, f]; split_ifs <;> rw [h12] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.sum_mul, hintikkaCodeWeight_def]
  rwa [← hdiff]

/-- For normalized probability distributions `pGen` and `pTarget`, depth-$k$ discriminator
equilibrium is equivalent to the binary cross-entropy adversarial min-max saddle-point bound
`adversarialValue pGen pTarget D ≤ -(2 * Real.log 2)`. -/
theorem isDiscriminatorEquilibrium_iff_adversarialValue_le {k : ℕ} {pGen pTarget : ι → ℝ}
    (hGen : ∀ i : ι, 0 ≤ pGen i) (hSumGen : ∑ i : ι, pGen i = 1)
    (hTarget : ∀ i : ι, 0 ≤ pTarget i) (hSumTarget : ∑ i : ι, pTarget i = 1) :
    IsDiscriminatorEquilibrium L S k pGen pTarget ↔
      ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
        (∀ i : ι, 0 < D i ∧ D i < 1) → adversarialValue pGen pTarget D ≤ -(2 * Real.log 2) :=
  ⟨fun heq _ hD hD01 ↦
      adversarialValue_le_of_isDiscriminatorEquilibrium S hGen hSumGen heq hD hD01,
   fun hopt ↦ isDiscriminatorEquilibrium_of_hintikkaCodeWeight_eq S
      (hintikkaCodeWeight_eq_of_adversarialValue_le S hGen hSumGen hTarget hSumTarget hopt)⟩

/-- Over a finite relational signature, distributional $\mathrm{FO}_k$-equivalence of probability
distributions is characterized by the binary cross-entropy adversarial min-max saddle-point bound
over `(0, 1)`-valued depth-$k$ bounded discriminators. -/
theorem isDistributionalDepthEquiv_iff_adversarialValue_le [Finite (Σ l, L.Relations l)]
    {k : ℕ} {pGen pTarget : ι → ℝ}
    (hGen : ∀ i : ι, 0 ≤ pGen i) (hSumGen : ∑ i : ι, pGen i = 1)
    (hTarget : ∀ i : ι, 0 ≤ pTarget i) (hSumTarget : ∑ i : ι, pTarget i = 1) :
    IsDistributionalDepthEquiv L S k pGen pTarget ↔
      ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
        (∀ i : ι, 0 < D i ∧ D i < 1) → adversarialValue pGen pTarget D ≤ -(2 * Real.log 2) := by
  rw [← prop_equilibrium_iff S,
    isDiscriminatorEquilibrium_iff_adversarialValue_le S hGen hSumGen hTarget hSumTarget]

/-- At depth-$k$ discriminator equilibrium, every generated structure `S i` in the support of
`pGen` (`0 < pGen i`) is depth-$k$ EF-equivalent to some target structure `S j` with
`0 < pTarget j`. -/
theorem equilibrium_support_exists_duplicatorWinsEF {k : ℕ} {pGen pTarget : ι → ℝ}
    (hGen : ∀ i : ι, 0 ≤ pGen i) (heq : IsDiscriminatorEquilibrium L S k pGen pTarget)
    {i : ι} (hi : 0 < pGen i) :
    ∃ j : ι, 0 < pTarget j ∧ DuplicatorWinsEF L k (S i) (S j) := by
  classical
  let c := L.hintikkaCode k (Fin.elim0 : Fin 0 → S i)
  have hcw : hintikkaCodeWeight S k pGen c = hintikkaCodeWeight S k pTarget c :=
    (isDiscriminatorEquilibrium_iff_hintikkaCodeWeight_eq S).mp heq c
  have hposGen : 0 < hintikkaCodeWeight S k pGen c := by
    rw [hintikkaCodeWeight_def]
    have hmem : i ∈ Finset.univ.filter
        (fun j : ι ↦ L.hintikkaCode k (Fin.elim0 : Fin 0 → S j) = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ ↦ hGen j) hmem)
  have hposTarget : 0 < hintikkaCodeWeight S k pTarget c := hcw ▸ hposGen
  rw [hintikkaCodeWeight_def] at hposTarget
  obtain ⟨j, hjmem, hjpos⟩ := Finset.exists_lt_of_sum_lt (by simpa using hposTarget :
    ∑ j : ι with L.hintikkaCode k (Fin.elim0 : Fin 0 → S j) = c, (0 : ℝ) < _)
  exact ⟨j, hjpos, duplicatorWinsEF_iff_hintikkaCode_eq.mpr (Finset.mem_filter.mp hjmem).2.symm⟩

/-- At depth-$k$ discriminator equilibrium with `pTarget` supported on models of `T`, every `S i`
with `0 < pGen i` is depth-$k$ EF-equivalent and $\mathrm{FO}_k$-indistinguishable from a target
model `(S j) ⊨ T` with `0 < pTarget j`. -/
theorem equilibrium_support_exists_model_duplicatorWinsEF {k : ℕ} {T : L.Theory}
    {pGen pTarget : ι → ℝ} (hGen : ∀ i : ι, 0 ≤ pGen i)
    (hModels : ∀ j : ι, 0 < pTarget j → (S j) ⊨ T)
    (heq : IsDiscriminatorEquilibrium L S k pGen pTarget) {i : ι} (hi : 0 < pGen i) :
    ∃ j : ι, 0 < pTarget j ∧ (S j) ⊨ T ∧
      DuplicatorWinsEF L k (S i) (S j) ∧ SentenceIndistinguishableUpTo L k (S i) (S j) := by
  obtain ⟨j, hjpos, hwin⟩ := equilibrium_support_exists_duplicatorWinsEF S hGen heq hi
  exact ⟨j, hjpos, hModels j hjpos, hwin, hwin.sentenceIndistinguishableUpTo⟩

/-- Every generated sample in the support of a Logical GAN at depth-$k$ discriminator equilibrium
wins the two-sided Extension-Probe game $\mathrm{EP}_k(T)$. -/
theorem equilibrium_support_extensionProbeWins {k : ℕ} {T : L.Theory} {pGen pTarget : ι → ℝ}
    (hGen : ∀ i : ι, 0 ≤ pGen i) (hModels : ∀ j : ι, 0 < pTarget j → (S j) ⊨ T)
    (heq : IsDiscriminatorEquilibrium L S k pGen pTarget) {i : ι} (hi : 0 < pGen i) :
    ExtensionProbeWins L k T (S i) := by
  obtain ⟨j, _, hjT, hwin, _⟩ :=
    equilibrium_support_exists_model_duplicatorWinsEF S hGen hModels heq hi
  exact extensionProbeWins_iff.mpr ⟨S j, inferInstance, hjT, hwin⟩

namespace LogicalGAN

variable {Ω : Type*} [Fintype Ω] {S : ι → Type w} [∀ i, L.Structure (S i)]
variable {k : ℕ} {T : L.Theory}

/-- A `LogicalGAN` is at equilibrium when `gan.pGen` and `gan.pTarget` are in depth-$k$
discriminator equilibrium. -/
def IsEquilibrium (gan : LogicalGAN L Ω ι S k T) : Prop :=
  IsDiscriminatorEquilibrium L S k gan.pGen gan.pTarget
/-- Unfolding characterization of `LogicalGAN.IsEquilibrium`. -/
@[simp, grind =] theorem isEquilibrium_iff (gan : LogicalGAN L Ω ι S k T) :
    gan.IsEquilibrium ↔ IsDiscriminatorEquilibrium L S k gan.pGen gan.pTarget := Iff.rfl
/-- Over a finite relational signature, a `LogicalGAN` is at equilibrium iff `gan.pGen` and
`gan.pTarget` are distributionally $\mathrm{FO}_k$-equivalent. -/
theorem prop_equilibrium_iff [Finite (Σ l, L.Relations l)] (gan : LogicalGAN L Ω ι S k T) :
    gan.IsEquilibrium ↔ IsDistributionalDepthEquiv L S k gan.pGen gan.pTarget :=
  Papers.arxiv_2510_22824.prop_equilibrium_iff S
/-- Over a finite relational signature, equilibrium of a `LogicalGAN`, distributional
$\mathrm{FO}_k$-equivalence, and Hintikka-code weight equality are equivalent. -/
theorem prop_equilibrium_tfae [Finite (Σ l, L.Relations l)] (gan : LogicalGAN L Ω ι S k T) :
    List.TFAE [gan.IsEquilibrium,
      IsDistributionalDepthEquiv L S k gan.pGen gan.pTarget,
      ∀ c : L.HintikkaCode k 0,
        hintikkaCodeWeight S k gan.pGen c = hintikkaCodeWeight S k gan.pTarget c] :=
  Papers.arxiv_2510_22824.prop_equilibrium_tfae S k gan.pGen gan.pTarget
/-- For any `LogicalGAN`, the constant discriminator `D ≡ 1/2` achieves adversarial value
`-2 * Real.log 2`. -/
theorem adversarialValue_const_half (gan : LogicalGAN L Ω ι S k T) :
    adversarialValue gan.pGen gan.pTarget (fun _ ↦ (1 : ℝ) / 2) = -(2 * Real.log 2) :=
  Papers.arxiv_2510_22824.adversarialValue_const_half gan.sum_pGen_eq_one gan.sum_pTarget
/-- A `LogicalGAN` is at equilibrium iff every `(0, 1)`-valued depth-$k$ bounded discriminator has
binary cross-entropy adversarial value at most `-2 * Real.log 2`. -/
theorem isEquilibrium_iff_adversarialValue_le (gan : LogicalGAN L Ω ι S k T) :
    gan.IsEquilibrium ↔
      ∀ D : ι → ℝ, IsDepthBoundedDiscriminator L S k D →
        (∀ i : ι, 0 < D i ∧ D i < 1) →
        adversarialValue gan.pGen gan.pTarget D ≤ -(2 * Real.log 2) :=
  isDiscriminatorEquilibrium_iff_adversarialValue_le S
    gan.pGen_nonneg gan.sum_pGen_eq_one gan.pTarget_nonneg gan.sum_pTarget
/-- At equilibrium of a `LogicalGAN`, every generated structure `S i` in the support of `gan.pGen`
matches some target model `(S j) ⊨ T` up to depth-$k$ EF and $\mathrm{FO}_k$. -/
theorem equilibrium_support_exists_model_duplicatorWinsEF (gan : LogicalGAN L Ω ι S k T)
    (heq : gan.IsEquilibrium) {i : ι} (hi : 0 < gan.pGen i) :
    ∃ j : ι, 0 < gan.pTarget j ∧ (S j) ⊨ T ∧
      DuplicatorWinsEF L k (S i) (S j) ∧ SentenceIndistinguishableUpTo L k (S i) (S j) :=
  Papers.arxiv_2510_22824.equilibrium_support_exists_model_duplicatorWinsEF S
    gan.pGen_nonneg (fun j hj ↦ gan.pTarget_models j hj.ne') heq hi
/-- At equilibrium of a `LogicalGAN`, every generated structure `S i` in the support of `gan.pGen`
wins the two-sided Extension-Probe game $\mathrm{EP}_k(T)$. -/
theorem equilibrium_support_extensionProbeWins (gan : LogicalGAN L Ω ι S k T)
    (heq : gan.IsEquilibrium) {i : ι} (hi : 0 < gan.pGen i) :
    ExtensionProbeWins L k T (S i) :=
  Papers.arxiv_2510_22824.equilibrium_support_extensionProbeWins S
    gan.pGen_nonneg (fun j hj ↦ gan.pTarget_models j hj.ne') heq hi
/-- At equilibrium of a `LogicalGAN`, every latent code `ω : Ω` with positive latent probability
generates a structure winning $\mathrm{EP}_k(T)$. -/
theorem equilibrium_latent_support_extensionProbeWins (gan : LogicalGAN L Ω ι S k T)
    (heq : gan.IsEquilibrium) :
    ∀ ω : Ω, 0 < gan.pLatent ω → ExtensionProbeWins L k T (S (gan.generator ω)) :=
  fun _ hω ↦ gan.equilibrium_support_extensionProbeWins heq (gan.pGen_pos_of_pLatent_pos hω)

end LogicalGAN

end IdealizedEquilibrium

/-! ### Non-Vacuity and Concrete Digraph Logical GAN Instantiation -/

section DigraphLogicalGANInstantiation

/-- Two-element family of `3`-vertex digraph carriers (`0` carries `Digraph.directedCycle 3`,
`1` carries `bidirectedCycle 3`). -/
@[expose] def digraphDemoFamily : Fin 2 → Type := fun _ ↦ Fin 3
/-- Evaluation of `digraphDemoFamily` at any index `i : Fin 2`. -/
theorem digraphDemoFamily_apply (i : Fin 2) : digraphDemoFamily i = Fin 3 := by rfl
/-- `Language.graph`-structures on `digraphDemoFamily`: index `0` is `Digraph.directedCycle 3`
and index `1` is `bidirectedCycle 3`. -/
local instance instDigraphDemoStruct :
    ∀ i : Fin 2, Language.graph.Structure (digraphDemoFamily i)
  | ⟨0, _⟩ => digraphStructure (Digraph.directedCycle 3)
  | ⟨1, _⟩ => digraphStructure (bidirectedCycle 3)
/-- Singleton target theory `{existsTwoOutNeighborsSentence}`. -/
def digraphDemoTheory : Language.graph.Theory := {existsTwoOutNeighborsSentence}
/-- Definitional unfolding of `digraphDemoTheory`. -/
theorem digraphDemoTheory_def : digraphDemoTheory = {existsTwoOutNeighborsSentence} := by rfl
/-- Index `1` of `digraphDemoFamily` (`bidirectedCycle 3`) satisfies `digraphDemoTheory`. -/
theorem digraphDemoFamily_one_models : (digraphDemoFamily 1) ⊨ digraphDemoTheory := by
  rw [digraphDemoTheory_def, Theory.model_singleton_iff]
  exact realize_existsTwoOutNeighborsSentence_bidirectedCycle (m := 3) (by decide)
/-- Index `0` of `digraphDemoFamily` (`Digraph.directedCycle 3`) does not satisfy
`existsTwoOutNeighborsSentence`. -/
theorem not_digraphDemoFamily_zero_realize :
    ¬ (digraphDemoFamily 0) ⊨ existsTwoOutNeighborsSentence :=
  not_realize_existsTwoOutNeighborsSentence_directedCycle (n := 3) (by decide)

/-- Concrete equilibrium `LogicalGAN` on `digraphDemoFamily` at depth $k = 3$ with latent space
`Fin 2`, where the generator always outputs `bidirectedCycle 3` matching the target. -/
noncomputable def digraphEquilibriumGAN :
    LogicalGAN Language.graph (Fin 2) (Fin 2) digraphDemoFamily 3 digraphDemoTheory where
  generator := fun _ ↦ 1
  pLatent := fun _ ↦ (1 : ℝ) / 2
  pLatent_nonneg := fun _ ↦ by norm_num
  sum_pLatent := by simp
  discriminator := fun _ ↦ (1 : ℝ) / 2
  discriminator_depthBounded := isDepthBoundedDiscriminator_const digraphDemoFamily 3 ((1 : ℝ) / 2)
  pTarget := fun i ↦ if i = 1 then 1 else 0
  pTarget_nonneg := fun i ↦ by split_ifs <;> norm_num
  sum_pTarget := by simp
  pTarget_models := fun i hi ↦ by
    fin_cases i
    · simp at hi
    · exact digraphDemoFamily_one_models

/-- The pushforward generator distribution of `digraphEquilibriumGAN` equals its target. -/
theorem digraphEquilibriumGAN_pGen_eq_pTarget :
    digraphEquilibriumGAN.pGen = digraphEquilibriumGAN.pTarget := by
  funext i; classical
  rw [LogicalGAN.pGen_def]
  fin_cases i <;> simp [digraphEquilibriumGAN]
/-- `digraphEquilibriumGAN` is in depth-$3$ discriminator equilibrium. -/
theorem digraphEquilibriumGAN_isEquilibrium : digraphEquilibriumGAN.IsEquilibrium := by
  rw [LogicalGAN.isEquilibrium_iff, digraphEquilibriumGAN_pGen_eq_pTarget]; intro D _; rfl
/-- `digraphEquilibriumGAN` is distributionally $\mathrm{FO}_3$-equivalent to its target. -/
theorem digraphEquilibriumGAN_isDistributionalDepthEquiv :
    IsDistributionalDepthEquiv Language.graph digraphDemoFamily 3
      digraphEquilibriumGAN.pGen digraphEquilibriumGAN.pTarget :=
  digraphEquilibriumGAN_isEquilibrium.isDistributionalDepthEquiv digraphDemoFamily
/-- Every sample generated by `digraphEquilibriumGAN` wins $\mathrm{EP}_3(\{\varphi\})$. -/
theorem digraphEquilibriumGAN_extensionProbeWins (ω : Fin 2) :
    ExtensionProbeWins Language.graph 3 digraphDemoTheory
      (digraphDemoFamily (digraphEquilibriumGAN.generator ω)) :=
  digraphEquilibriumGAN.equilibrium_latent_support_extensionProbeWins
    digraphEquilibriumGAN_isEquilibrium ω (by dsimp [digraphEquilibriumGAN]; norm_num)

/-- Concrete non-equilibrium `LogicalGAN` on `digraphDemoFamily` at depth $k = 3$: the generator
outputs `Digraph.directedCycle 3` while the target is supported on `bidirectedCycle 3`,
separated by `existsTwoOutNeighborsSentence`. -/
noncomputable def digraphNonEquilibriumGAN :
    LogicalGAN Language.graph (Fin 2) (Fin 2) digraphDemoFamily 3 digraphDemoTheory where
  generator := fun _ ↦ 0
  pLatent := fun _ ↦ (1 : ℝ) / 2
  pLatent_nonneg := fun _ ↦ by norm_num
  sum_pLatent := by simp
  discriminator := sentenceIndicator Language.graph digraphDemoFamily existsTwoOutNeighborsSentence
  discriminator_depthBounded := isDepthBoundedDiscriminator_sentenceIndicator digraphDemoFamily
    (by simp [quantifierRank_existsTwoOutNeighborsSentence])
  pTarget := fun i ↦ if i = 1 then 1 else 0
  pTarget_nonneg := fun i ↦ by split_ifs <;> norm_num
  sum_pTarget := by simp
  pTarget_models := fun i hi ↦ by
    fin_cases i
    · simp at hi
    · exact digraphDemoFamily_one_models

/-- Expected score of `sentenceIndicator Language.graph digraphDemoFamily
existsTwoOutNeighborsSentence` under the generator distribution of `digraphNonEquilibriumGAN`
is `0`. -/
theorem digraphNonEquilibriumGAN_expectedScore_pGen :
    expectedScore digraphNonEquilibriumGAN.pGen
      (sentenceIndicator Language.graph digraphDemoFamily existsTwoOutNeighborsSentence) = 0 := by
  classical
  have h1 : (digraphDemoFamily 1) ⊨ existsTwoOutNeighborsSentence :=
    realize_existsTwoOutNeighborsSentence_bidirectedCycle (m := 3) (by decide)
  rw [expectedScore_def, Fin.sum_univ_two,
    sentenceIndicator_of_not_realize digraphDemoFamily not_digraphDemoFamily_zero_realize,
    sentenceIndicator_of_realize digraphDemoFamily h1]
  simp [LogicalGAN.pGen_def, digraphNonEquilibriumGAN]
/-- Expected score of `sentenceIndicator Language.graph digraphDemoFamily
existsTwoOutNeighborsSentence` under the target distribution of `digraphNonEquilibriumGAN`
is `1`. -/
theorem digraphNonEquilibriumGAN_expectedScore_pTarget :
    expectedScore digraphNonEquilibriumGAN.pTarget
      (sentenceIndicator Language.graph digraphDemoFamily existsTwoOutNeighborsSentence) = 1 := by
  classical
  have h1 : (digraphDemoFamily 1) ⊨ existsTwoOutNeighborsSentence :=
    realize_existsTwoOutNeighborsSentence_bidirectedCycle (m := 3) (by decide)
  rw [expectedScore_def, Fin.sum_univ_two,
    sentenceIndicator_of_not_realize digraphDemoFamily not_digraphDemoFamily_zero_realize,
    sentenceIndicator_of_realize digraphDemoFamily h1]
  simp [digraphNonEquilibriumGAN]
/-- `digraphNonEquilibriumGAN` fails depth-$3$ discriminator equilibrium, witnessed concretely by
`sentenceIndicator Language.graph digraphDemoFamily existsTwoOutNeighborsSentence`. -/
theorem not_digraphNonEquilibriumGAN_isEquilibrium : ¬ digraphNonEquilibriumGAN.IsEquilibrium := by
  intro heq
  have hD : IsDepthBoundedDiscriminator Language.graph digraphDemoFamily 3
      (sentenceIndicator Language.graph digraphDemoFamily existsTwoOutNeighborsSentence) :=
    isDepthBoundedDiscriminator_sentenceIndicator digraphDemoFamily
      (by simp [quantifierRank_existsTwoOutNeighborsSentence])
  have hEq := heq _ hD
  rw [digraphNonEquilibriumGAN_expectedScore_pGen,
    digraphNonEquilibriumGAN_expectedScore_pTarget] at hEq
  norm_num at hEq

end DigraphLogicalGANInstantiation

end Papers.arxiv_2510_22824
